#!/usr/bin/env janet

# Generates Table 1 from the paper as Markdown, LaTeX, and optionally PDF.
# Reads verify .jdn (from verify.janet) and perf .jdn (from perf.janet).

(import ./util)

(def usage
  ``
  Usage: janet table.janet [--verify <path>] [--perf <path>] [--output <path>] [--pdf] [--help]

    --verify:  Path to a verify .jdn result file, or a directory from which
               the latest verify-*.jdn is used automatically.
    --perf:    Path to a perf .jdn result file, or a directory from which
               the latest perf-*.jdn is used automatically.
    --output:  Directory to save output files (default: current directory)
    --pdf:     Compile the generated .tex file to PDF after writing it.
    --help:    Print this usage information.
  ``)

# Loading
# ------------------------------------------------------------------------------
(defn latest-jdn [dir prefix]
  (def files
    (->> (os/dir dir)
         (filter (fn [f] (and (string/has-prefix? prefix f)
                              (string/has-suffix? ".jdn" f))))
         sort))
  (when (not (empty? files))
    (string dir "/" (last files))))

(defn load-jdn [path]
  (parse (slurp path)))

(defn resolve-path [path prefix]
  (if (= :directory ((os/stat path) :mode))
    (latest-jdn path prefix)
    path))

# Static metadata for the evaluation table.
# Properties: FP = FiltPart, InvFP = FiltPartInv, Inj = Injective, Equiv = Equiv
# #S = number of scatter operations (including the mk_flag_array helper's);
# #A = number of non-trivial annotations; #U = unique annotations up to renaming.
# :tex-name and :properties-tex are used in LaTeX rows (matching the thesis table).
# ------------------------------------------------------------------------------
(def program-order
  [:max-match :mis :bfs :quickhull :fft :primes :lavaMD :srad :kmeans-ker
   :partition :partition3 :seg-part :filter :filter-irreg])

(def program-meta
  {:max-match    {:md "max_match"     :tex-name `$\mathit{max\_match}$`     :properties "Range, Equiv, Inj, FP" :properties-tex `$\mathsf{Range}$,~$\mathsf{Equiv}$,~$\mathsf{Inj}$,~$\mathsf{FP}$` :num-s 6 :num-a 20 :num-u 7}
   :mis          {:md "MIS"           :tex-name `$\mathit{MIS}$`            :properties "Range, Mono, For"                 :properties-tex `$\mathsf{Range}$,~$\mathsf{Mono}$,~$\mathsf{For}$`                  :num-s 4 :num-a 20 :num-u 7}
   :fft          {:md "FFT"           :tex-name `$\mathit{FFT}$`            :properties "Range, Inj"                   :properties-tex `$\mathsf{Range}$,~$\mathsf{Inj}$`                    :num-s 1 :num-a 3 :num-u 2}
   :primes       {:md "primes"        :tex-name `$\mathit{primes}$`         :properties "Range, FP"             :properties-tex `$\mathsf{Range}$,~$\mathsf{FP}$`              :num-s 3 :num-a 24 :num-u 9}
   :kmeans-ker   {:md "kmeans_ker"    :tex-name `$\mathit{kmeans\_ker}$`    :properties "Range"                 :properties-tex `$\mathsf{Range}$`                  :num-s 0 :num-a 7 :num-u 4}
   :partition    {:md "partition"     :tex-name `$\mathit{partition}$`      :properties "Equiv, FP"             :properties-tex `$\mathsf{Equiv}$,~$\mathsf{FP}$`              :num-s 1 :num-a 1 :num-u 1}
   :partition3   {:md "partition3"    :tex-name `$\mathit{partition3}$`     :properties "Equiv, FP"             :properties-tex `$\mathsf{Equiv}$,~$\mathsf{FP}$`              :num-s 1 :num-a 2 :num-u 2}
   :seg-part     {:md "seg_partition" :tex-name `$\mathit{seg\_partition}$` :properties "Range, Equiv, FP"      :properties-tex `$\mathsf{Range}$,~$\mathsf{Equiv}$,~$\mathsf{FP}$`       :num-s 2 :num-a 10 :num-u 6}
   :filter       {:md "filter"        :tex-name `$\mathit{filter}$`         :properties "Equiv, FP"             :properties-tex `$\mathsf{Equiv}$,~$\mathsf{FP}$`              :num-s 1 :num-a 2 :num-u 2}
   :filter-irreg {:md "filter_irreg"  :tex-name `$\mathit{filter\_irreg}$`  :properties "Range, Equiv, InvFP"   :properties-tex `$\mathsf{Range}$,~$\mathsf{Equiv}$,~$\mathsf{InvFP}$`    :num-s 2 :num-a 7 :num-u 5}
   :quickhull    {:md "quickhull"     :tex-name `$\mathit{quickhull}$`      :properties "Range, InvFP, FP"        :properties-tex `$\mathsf{Range}$,~$\mathsf{InvFP}$,~$\mathsf{FP}$`      :num-s 8 :num-a 17 :num-u 12}
   :bfs          {:md "BFS"           :tex-name `$\mathit{BFS}$`            :properties "Range, Mono, Inj, FP, For"     :properties-tex `$\mathsf{Range}$,~$\mathsf{Mono}$,~$\mathsf{Inj}$,~$\mathsf{FP}$,~$\mathsf{For}$`   :num-s 4 :num-a 28 :num-u 8}
   :lavaMD       {:md "lavaMD"        :tex-name `$\mathit{lavaMD}$`         :properties "Range"                 :properties-tex `$\mathsf{Range}$`                  :num-s 0 :num-a 6 :num-u 3}
   :srad         {:md "srad"          :tex-name `$\mathit{srad}$`           :properties "Range"                 :properties-tex `$\mathsf{Range}$`                  :num-s 0 :num-a 12 :num-u 3}
})

# Formatting helpers
# ------------------------------------------------------------------------------
(defn fmt-secs [n]
  (if n (string/format "%.1fs" n) "N/A"))

(defn fmt-pct [n]
  (if n (string/format "%d%%" (math/round n)) "N/A"))

(defn fmt-pct-tex [n]
  (if n (string/format "%d\\%%" (math/round n)) "---"))

(defn fmt-ms [us]
  (if us (string/format "%dms" (math/round (/ us 1000))) "N/A"))

(defn fmt-ms-tex [us]
  (if us (string/format "%d" (math/round (/ us 1000))) "---"))

(defn fmt-speedup [a b]
  (if (and a b (> b 0))
    (string/format "%.1f×" (/ a b))
    "N/A"))

(defn fmt-speedup-tex [a b]
  (if (and a b (> b 0))
    (string/format "$%.1f\\times$" (/ a b))
    "---"))

(defn fmt-speedup-opt-tex [a b]
  (if (and a b (> b 0))
    (string/format "$%.2f\\times$" (/ a b))
    "---"))

# Markdown rendering
# ------------------------------------------------------------------------------
(defn str-width [s] (count |(not= (band $ 0xC0) 0x80) s))

(defn pad-right [s w]
  (string s (string/repeat " " (- w (str-width s)))))

(defn mk-md-table [headers rows]
  (def col-widths
    (map (fn [i]
           (max (str-width (string (headers i)))
                (max ;(map (fn [r] (str-width (string (r i)))) rows))))
         (range (length headers))))
  (defn fmt-row [cells]
    (string "| "
      (string/join
        (map (fn [i] (pad-right (string (cells i)) (col-widths i)))
             (range (length cells)))
        " | ")
      " |"))
  (string/join
    [(fmt-row headers)
     (string "|" (string/join (map (fn [w] (string/repeat "-" (+ w 2))) col-widths) "|") "|")
     ;(map fmt-row rows)]
    "\n"))

(defn render-markdown-verify [verify]
  (defn v [key field] (get-in verify [key field]))
  (def headers ["Program" "Properties" "Safe" "#S" "#A" "#U" "Check time" "% Compile"])
  (def rows
    (map (fn [key]
           (def m (program-meta key))
           [(m :md)
            (m :properties)
            (if (get-in verify [key :safe]) "✓" "✗")
            (string (m :num-s))
            (string (m :num-a))
            (string (m :num-u))
            (fmt-secs (v key :prop-time))
            (fmt-pct  (v key :pct))])
         program-order))
  (mk-md-table headers rows))

(defn render-markdown-perf [perf]
  (def kmeans    (get perf :kmeans    @{}))
  (def partition (get perf :partition2 @{}))
  (def headers ["Program" "Data" "Dyn." "Speedup (static)" "+Opt"])
  (def rows
    @[;(map (fn [ds]
              (def entry (get kmeans ds @{}))
              ["kmeans_ker" ds
               (fmt-ms (get entry :dyn))
               (fmt-speedup (get entry :dyn) (get entry :static))
               "N/A"])
            ["movielens" "nytimes" "scrna"])
      ;(map (fn [sz]
              (def entry (get partition sz @{}))
              ["partition" sz
               (fmt-ms (get entry :dyn))
               (fmt-speedup (get entry :dyn) (get entry :static))
               (fmt-speedup (get entry :static) (get entry :static-opt))])
            ["50M" "100M" "200M"])])
  (mk-md-table headers rows))

(defn render-markdown [verify perf]
  (string
    "## Table 1 (left): Verification results\n\n"
    (render-markdown-verify verify)
    "\n\n"
    "## Table 1 (right): Performance results\n\n"
    (render-markdown-perf perf)
    "\n"))

# LaTeX rendering
# ------------------------------------------------------------------------------
(defn fmt-secs-si [n]
  (cond
    (nil? n) "---"
    (< n 0.05) `$<$\SI{0.1}{\second}`
    (string/format `\SI{%.1f}{\second}` n)))

(defn fmt-pct-si [n]
  (if n (string/format `\SI{%d}{\percent}` (math/round n)) "---"))

(defn render-latex-verify [verify]
  (defn v [key field] (get-in verify [key field]))
  (def rows
    (map (fn [key]
           (def m (program-meta key))
           (string/format "%s & %s & %s & %d & %d & %d & %s & %s \\\\"
             (m :tex-name)
             (m :properties-tex)
             (if (get-in verify [key :safe]) `$\checkmark$` `$\times$`)
             (m :num-s)
             (m :num-a)
             (m :num-u)
             (fmt-secs-si (v key :prop-time))
             (fmt-pct-si (v key :pct))))
         program-order))
  (string/join
    [`\begin{table*}[t]`
     `\centering`
     `\small`
     `\begin{tabular}{lrrrrrrr}`
     `                       & \textsc{Properties \&} &               &              &              &              & \textsc{Check} & \textsc{\% of Com-}\\`
     `\textsc{Program}       & \textsc{annotations}   & \textsc{Safe} & \textsc{\#S} & \textsc{\#A} & \textsc{\#U} & \textsc{time}  & \textsc{pile time}\\`
     `\midrule`
     ;rows
     `\end{tabular}`
     `\caption{%`
     `  Evaluation summary of verified properties.`
     `  FP abbreviates FiltPart.`
     `  \textsc{Safe}: all indexing and scatters are verified.`
     `  \textsc{\#S} and \textsc{\#A} count scatters and annotations (excluding annotations of the $\True$ property).`
     `  \textsc{\#U} counts the unique annotations among them (up to variable`
     `  renaming).`
     `  Check time measures \system's total runtime on an Apple M4 chip (i.e.,`
     `  inferring index functions, inferring properties, rewriting, and solving`
     `  queries).`
     `  Compile time includes check time.}`
     `\label{tab:eval:verify}`
     `\end{table*}`]
    "\n"))

(defn render-latex-perf [perf]
  (def kmeans    (get perf :kmeans    @{}))
  (def partition (get perf :partition2 @{}))
  (defn rows [name ks entry-fn opt?]
    (map (fn [i]
           (def k (get ks i))
           (def entry (entry-fn k))
           (string/format "%s & %s & %s & %s & %s \\\\"
             (if (= i 0) name "")
             k
             (fmt-ms-tex (get entry :dyn))
             (fmt-speedup-tex (get entry :dyn) (get entry :static))
             (if opt? (fmt-speedup-opt-tex (get entry :static) (get entry :static-opt)) "")))
         (range (length ks))))
  (string/join
    [`\begin{table}`
     `\centering`
     `\begin{tabular}{llrrr}`
     `\textsc{Program} & \textsc{Data} & \textsc{Dynamic \ ($ms$)} & \textsc{Static} & $+$\textsc{Opt} \\`
     `\midrule`
     ;(rows `$\mathit{kmeans\_ker}$` ["movielens" "nytimes" "scrna"] |(get kmeans $ @{}) false)
     `\addlinespace`
     ;(rows `$\mathit{partition}$` ["50M" "100M" "200M"] |(get partition $ @{}) true)
     `\end{tabular}`
     `\caption{%`
     `  NVIDIA A100 performance with dynamic checks (\textsc{Dynamic}) as baseline.`
     `  \textsc{Static} shows speedup over dynamic checks.`
     `  \textsc{+Opt} additionally removes scattered array initialization`
     `  (speedup over \textsc{Static}).}`
     `\label{tab:eval:perf}`
     `\end{table}`]
    "\n"))

(defn render-latex-figure [verify perf]
  (string (render-latex-verify verify) "\n\n" (render-latex-perf perf) "\n"))

(defn render-latex-document [verify perf]
  (string/join
    [`\documentclass{article}`
     `\usepackage{amssymb}`
     `\usepackage{booktabs}`
     `\usepackage{siunitx}`
     `\providecommand{\system}{PropProp}`
     `\providecommand{\True}{\mathrm{true}}`
     `\begin{document}`
     (render-latex-figure verify perf)
     `\end{document}`]
    "\n"))

# Main
# ------------------------------------------------------------------------------
(defn main [& args]
  (def rest (slice args 1))
  (when (or (find-index |(= $ "--help") rest) (empty? rest))
    (print usage)
    (os/exit 0))

  (util/check-unknown-args rest ["--verify" "--perf" "--output" "--pdf" "--help"])

  (def verify-arg (util/get-arg "--verify" rest false))
  (def perf-arg   (util/get-arg "--perf"   rest false))

  (unless (or verify-arg perf-arg)
    (eprintf "ERROR: at least one of --verify or --perf is required\n")
    (print usage)
    (os/exit 1))

  (def output-path (or (util/get-arg "--output" rest false) "."))
  (def render-pdf? (find-index |(= $ "--pdf") rest))

  (def verify-path (when verify-arg (resolve-path verify-arg "verify-")))
  (def perf-path   (when perf-arg   (resolve-path perf-arg   "perf-")))

  (def verify (if verify-path (load-jdn verify-path) @{}))
  (def perf   (if perf-path   (load-jdn perf-path)   @{}))

  (def ts       (util/mk-timestamp))
  (def md-file  (string output-path "/table1-" ts ".md"))
  (def tex-file (string output-path "/table1-" ts ".tex"))
  (def pdf-file (string output-path "/table1-" ts ".pdf"))

  (util/mkdirp output-path)
  (spit md-file  (render-markdown verify perf))
  (spit tex-file (render-latex-document verify perf))
  (if render-pdf?
    (do
      (util/run ["latexmk" "-pdf" "-interaction=nonstopmode"
                 (string "-outdir=" output-path) tex-file])
      (util/run ["latexmk" "-c" (string "-outdir=" output-path) tex-file])
      (printf "Results saved to %s, %s, and %s\n" md-file tex-file pdf-file))
    (printf "Results saved to %s and %s\n" md-file tex-file)))
