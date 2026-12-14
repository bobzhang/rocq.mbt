// Port of tools/coqdoc/coqdoc.css and tools/coqdoc/coqdoc.sty: the style
// files copied next to the output, embedded (Unicode text, written in
// UTF-8); a test checks that they are identical to the upstream files.

///|
/// The contents of [coqdoc.css].
let coqdoc_css : String =
  #|body { padding: 0px 0px;
  #|       margin: 0px 0px; 
  #|       background-color: white }
  #|
  #|#page { display: block;
  #|        padding: 0px;
  #|        margin: 0px;
  #|        padding-bottom: 10px; }
  #|
  #|#header { display: block;
  #|          position: relative;
  #|          padding: 0;
  #|          margin: 0;
  #|          vertical-align: middle;
  #|          border-bottom-style: solid;
  #|          border-width: thin }
  #|
  #|#header h1 { padding: 0; 
  #|             margin: 0;}
  #|
  #|
  #|/* Contents */
  #|
  #|#main{ display: block;
  #|       padding: 10px;
  #|       font-family: sans-serif;
  #|       font-size: 100%;
  #|       line-height: 100% }
  #|
  #|#main  h1 { line-height: 95% } /* allow for multi-line headers */
  #|
  #|#main  a.idref:visited {color : #416DFF; text-decoration : none; }
  #|#main  a.idref:link {color : #416DFF; text-decoration : none; }
  #|#main  a.idref:hover {text-decoration : none; }
  #|#main  a.idref:active {text-decoration : none; }
  #|
  #|#main  a.modref:visited {color : #416DFF; text-decoration : none; }
  #|#main  a.modref:link {color : #416DFF; text-decoration : none; }
  #|#main  a.modref:hover {text-decoration : none; }
  #|#main  a.modref:active {text-decoration : none; }
  #|
  #|#main .keyword { color : #cf1d1d }
  #|#main { color: black }
  #|
  #|.section { background-color: rgb(60%,60%,100%);
  #|           padding-top: 13px; 
  #|           padding-bottom: 13px; 
  #|           padding-left: 3px; 
  #|           margin-top: 5px;
  #|           margin-bottom: 5px;
  #|           font-size : 175% }
  #|
  #|h2.section { background-color: rgb(80%,80%,100%);
  #|             padding-left: 3px; 
  #|             padding-top: 12px; 
  #|             padding-bottom: 10px; 
  #|             font-size : 130% }
  #|
  #|h3.section { background-color: rgb(90%,90%,100%);
  #|             padding-left: 3px; 
  #|             padding-top: 7px; 
  #|             padding-bottom: 7px; 
  #|             font-size : 115% }
  #|
  #|h4.section { 
  #|/*
  #|                   background-color: rgb(80%,80%,80%);
  #|                   max-width: 20em;
  #|                   padding-left: 5px; 
  #|                   padding-top: 5px; 
  #|                   padding-bottom: 5px; 
  #|*/
  #|                   background-color: white;
  #|                   padding-left: 0px; 
  #|                   padding-top: 0px; 
  #|                   padding-bottom: 0px; 
  #|                   font-size : 100%;
  #|                   font-weight : bold;
  #|                   text-decoration : underline;
  #| }
  #|
  #|#main .doc { margin: 0px;
  #|             font-family: sans-serif;
  #|             font-size: 100%;
  #|	     line-height: 125%;
  #|             max-width: 40em;
  #|             color: black;
  #|	     padding: 10px;
  #|             background-color: #90bdff }
  #|
  #|.inlinecode { 
  #|    display: inline;
  #|/*    font-size: 125%; */
  #|    color: #666666;
  #|    font-family: monospace } 
  #|
  #|.doc .inlinecode { 
  #|    display: inline;
  #|    font-size: 120%; 
  #|    color: rgb(30%,30%,70%);
  #|    font-family: monospace } 
  #|
  #|.doc .inlinecode .id { 
  #|    color: rgb(30%,30%,70%); 
  #|} 
  #|
  #|.inlinecodenm { 
  #|    display: inline;
  #|    color: #444444;
  #|}
  #|
  #|.doc .code { 
  #|    display: inline;
  #|    font-size: 120%; 
  #|    color: rgb(30%,30%,70%); 
  #|    font-family: monospace } 
  #|
  #|.comment { 
  #|    display: inline;
  #|    font-family: monospace;
  #|    color: rgb(50%,50%,80%); 
  #|} 
  #|
  #|.code { 
  #|    display: block;
  #|/*  padding-left: 15px; */
  #|    font-size: 110%; 
  #|    font-family: monospace;
  #| } 
  #|
  #|table.infrule {
  #|  border: 0px;
  #|  margin-left: 50px;
  #|  margin-top: 10px;
  #|  margin-bottom: 10px;
  #|}
  #|
  #|td.infrule {
  #|    font-family: monospace;
  #|    text-align: center;
  #|/*    color: rgb(35%,35%,70%);  */
  #|    padding: 0px;
  #|    line-height: 100%;
  #|}
  #|
  #|tr.infrulemiddle hr {
  #|    margin: 1px 0 1px 0;
  #|}
  #|
  #|.infrulenamecol {
  #|    color: rgb(60%,60%,60%); 
  #|    font-size: 80%;
  #|    padding-left: 1em;
  #|    padding-bottom: 0.1em
  #|}
  #|
  #|/* Pied de page */
  #|
  #|#footer { font-size: 65%;
  #|          font-family: sans-serif; }
  #|
  #|/* Identifiers: <span class="id" title="...">) */
  #|
  #|.id { display: inline; }
  #|
  #|.id[title="constructor"] {
  #|    color: rgb(60%,0%,0%);
  #|}
  #|
  #|.id[title="var"] {
  #|    color: rgb(40%,0%,40%);
  #|}
  #|
  #|.id[title="variable"] {
  #|    color: rgb(40%,0%,40%);
  #|}
  #|
  #|.id[title="definition"] {
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[title="abbreviation"] {
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[title="lemma"] {
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[title="instance"] {
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[title="projection"] {
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[title="method"] {
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[title="inductive"] {
  #|    color: rgb(0%,0%,80%);
  #|}
  #|
  #|.id[title="record"] {
  #|    color: rgb(0%,0%,80%);
  #|}
  #|
  #|.id[title="class"] {
  #|    color: rgb(0%,0%,80%);
  #|}
  #|
  #|.id[title="keyword"] {
  #| color : #cf1d1d;
  #|/*     color: black; */
  #|}
  #|
  #|/* Deprecated rules using the 'type' attribute of <span> (not xhtml valid) */
  #|
  #|.id[type="constructor"] { 
  #|    color: rgb(60%,0%,0%);
  #|}
  #|
  #|.id[type="var"] { 
  #|    color: rgb(40%,0%,40%);
  #|}
  #|
  #|.id[type="variable"] { 
  #|    color: rgb(40%,0%,40%);
  #|}
  #|
  #|.id[title="binder"] {
  #|    color: rgb(40%,0%,40%);
  #|}
  #|
  #|.id[type="definition"] { 
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[type="abbreviation"] { 
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[type="lemma"] { 
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[type="instance"] { 
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[type="projection"] { 
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[type="method"] { 
  #|    color: rgb(0%,40%,0%);
  #|}
  #|
  #|.id[type="inductive"] { 
  #|    color: rgb(0%,0%,80%);
  #|}
  #|
  #|.id[type="record"] { 
  #|    color: rgb(0%,0%,80%);
  #|}
  #|
  #|.id[type="class"] { 
  #|    color: rgb(0%,0%,80%);
  #|}
  #|
  #|.id[type="keyword"] { 
  #| color : #cf1d1d;
  #|/*     color: black; */
  #|}
  #|
  #|.inlinecode .id {
  #|    color: rgb(0%,0%,0%);
  #|}
  #|
  #|
  #|/* TOC */
  #|
  #|#toc h2 {
  #|    padding: 10px;
  #|    background-color: rgb(60%,60%,100%);
  #|}
  #|
  #|#toc li {
  #|    padding-bottom: 8px;
  #|}
  #|
  #|/* Index */
  #|
  #|#index {
  #|    margin: 0;
  #|    padding: 0;
  #|    width: 100%;
  #|}
  #|
  #|#index #frontispiece {
  #|    margin: 1em auto;
  #|    padding: 1em;
  #|    width: 60%;
  #|}
  #|
  #|.booktitle { font-size : 140%  }
  #|.authors { font-size : 90%;
  #|	         line-height: 115%;  }
  #|.moreauthors { font-size : 60%  }
  #|
  #|#index #entrance {
  #|    text-align: center;
  #|}
  #|
  #|#index #entrance .spacer {
  #|    margin: 0 30px 0 30px;
  #|}
  #|
  #|#index #footer {
  #|    position: absolute;
  #|    bottom: 0;
  #|}
  #|
  #|.paragraph {
  #|    height: 0.75em;
  #|}
  #|
  #|ul.doclist {
  #|    margin-top: 0em;
  #|    margin-bottom: 0em;
  #|}
  #|
  #|.code :target {
  #|    border: 2px solid #D4D4D4;
  #|    background-color: #e5eecc;
  #|}
  #|

///|
/// The contents of [coqdoc.sty].
let coqdoc_sty : String =
  #|
  #|% This is coqdoc.sty, by Jean-Christophe Filliâtre
  #|% This LaTeX package is used by coqdoc (http://www.lri.fr/~filliatr/coqdoc)
  #|%
  #|% You can modify the following macros to customize the appearance
  #|% of the document.
  #|
  #|\NeedsTeXFormat{LaTeX2e}
  #|\ProvidesPackage{coqdoc}[2002/02/11]
  #|
  #|% % Headings
  #|% \usepackage{fancyhdr}
  #|% \newcommand{\coqdocleftpageheader}{\thepage\ -- \today}
  #|% \newcommand{\coqdocrightpageheader}{\today\ -- \thepage}
  #|% \pagestyle{fancyplain}
  #|
  #|% %BEGIN LATEX
  #|% \headsep 8mm
  #|% \renewcommand{\plainheadrulewidth}{0.4pt}
  #|% \renewcommand{\plainfootrulewidth}{0pt}
  #|% \lhead[\coqdocleftpageheader]{\leftmark}
  #|% \rhead[\leftmark]{\coqdocrightpageheader}
  #|% \cfoot{}
  #|% %END LATEX
  #|
  #|% Hevea puts to much space with \medskip and \bigskip
  #|%HEVEA\renewcommand{\medskip}{}
  #|%HEVEA\renewcommand{\bigskip}{}
  #|
  #|
  #|%HEVEA\newcommand{\lnot}{\coqwkw{not}}
  #|%HEVEA\newcommand{\lor}{\coqwkw{or}}
  #|%HEVEA\newcommand{\land}{\&}
  #|
  #|% own name
  #|\newcommand{\coqdoc}{\textsf{coqdoc}}
  #|
  #|% pretty underscores (the package fontenc causes ugly underscores)
  #|%BEGIN LATEX
  #|\def\_{\kern.08em\vbox{\hrule width.35em height.6pt}\kern.08em}
  #|%END LATEX
  #|
  #|% macro for typesetting keywords
  #|\newcommand{\coqdockw}[1]{\texttt{#1}}
  #|
  #|% macro for typesetting variable identifiers
  #|\newcommand{\coqdocvar}[1]{\textit{#1}}
  #|
  #|% macro for typesetting constant identifiers
  #|\newcommand{\coqdoccst}[1]{\textsf{#1}}
  #|
  #|% macro for typesetting module identifiers
  #|\newcommand{\coqdocmod}[1]{\textsc{\textsf{#1}}}
  #|
  #|% macro for typesetting module constant identifiers (e.g. Parameters in
  #|% module types)
  #|\newcommand{\coqdocax}[1]{\textsl{\textsf{#1}}}
  #|
  #|% macro for typesetting inductive type identifiers
  #|\newcommand{\coqdocind}[1]{\textbf{\textsf{#1}}}
  #|
  #|% macro for typesetting constructor identifiers
  #|\newcommand{\coqdocconstr}[1]{\textsf{#1}}
  #|
  #|% macro for typesetting tactic identifiers
  #|\newcommand{\coqdoctac}[1]{\texttt{#1}}
  #|
  #|% These are the real macros used by coqdoc, their typesetting is 
  #|% based on the above macros by default.
  #|
  #|\newcommand{\coqdoclibrary}[1]{\coqdoccst{#1}}
  #|\newcommand{\coqdocinductive}[1]{\coqdocind{#1}}
  #|\newcommand{\coqdocdefinition}[1]{\coqdoccst{#1}}
  #|\newcommand{\coqdocvariable}[1]{\coqdocvar{#1}}
  #|\newcommand{\coqdocbinder}[1]{\coqdocvar{#1}}
  #|\newcommand{\coqdocconstructor}[1]{\coqdocconstr{#1}}
  #|\newcommand{\coqdoclemma}[1]{\coqdoccst{#1}}
  #|\newcommand{\coqdocclass}[1]{\coqdocind{#1}}
  #|\newcommand{\coqdocinstance}[1]{\coqdoccst{#1}}
  #|\newcommand{\coqdocmethod}[1]{\coqdoccst{#1}}
  #|\newcommand{\coqdocabbreviation}[1]{\coqdoccst{#1}}
  #|\newcommand{\coqdocrecord}[1]{\coqdocind{#1}}
  #|\newcommand{\coqdocprojection}[1]{\coqdoccst{#1}}
  #|\newcommand{\coqdocnotation}[1]{\coqdockw{#1}}
  #|\newcommand{\coqdocsection}[1]{\coqdoccst{#1}}
  #|\newcommand{\coqdocaxiom}[1]{\coqdocax{#1}}
  #|\newcommand{\coqdocmodule}[1]{\coqdocmod{#1}}
  #|
  #|% Environment encompassing code fragments
  #|% !!! CAUTION: This environment may have empty contents
  #|\newenvironment{coqdoccode}{}{}
  #|
  #|% Environment for comments
  #|\newenvironment{coqdoccomment}{\tt(*}{*)}
  #|
  #|% newline and indentation 
  #|%BEGIN LATEX
  #|% Base indentation length
  #|\newlength{\coqdocbaseindent}
  #|\setlength{\coqdocbaseindent}{0em}
  #|
  #|% Beginning of a line without any Rocq indentation
  #|\newcommand{\coqdocnoindent}{\noindent\kern\coqdocbaseindent}
  #|% Beginning of a line with a given Rocq indentation
  #|\newcommand{\coqdocindent}[1]{\noindent\kern\coqdocbaseindent\noindent\kern#1}
  #|% End-of-the-line
  #|\newcommand{\coqdoceol}{\hspace*{\fill}\setlength\parskip{0pt}\par}
  #|% Empty lines (in code only)
  #|\newcommand{\coqdocemptyline}{\vskip 0.4em plus 0.1em minus 0.1em}
  #|
  #|\usepackage{ifpdf}
  #|\ifpdf
  #|  \RequirePackage{hyperref}
  #|  \hypersetup{raiselinks=true,colorlinks=true,linkcolor=black}
  #|
  #|  % To do indexing, use something like:
  #|  % \usepackage{multind}
  #|  % \newcommand{\coqdef}[3]{\hypertarget{coq:#1}{\index{coq}{#1@#2|hyperpage}#3}}
  #|
  #|  \newcommand{\coqdef}[3]{\phantomsection\hypertarget{coq:#1}{#3}}
  #|  \newcommand{\coqref}[2]{\hyperlink{coq:#1}{#2}}
  #|  \newcommand{\coqexternalref}[3]{\href{#1.html\##2}{#3}}
  #|
  #|  \newcommand{\identref}[2]{\hyperlink{coq:#1}{\textsf {#2}}}
  #|  \newcommand{\coqlibrary}[3]{\cleardoublepage\phantomsection
  #|    \hypertarget{coq:#1}{\chapter{#2\texorpdfstring{\coqdoccst}{}{#3}}}}
  #|\else
  #|  \newcommand{\coqdef}[3]{#3}
  #|  \newcommand{\coqref}[2]{#2}
  #|  \newcommand{\coqexternalref}[3]{#3}
  #|  \newcommand{\texorpdfstring}[2]{#1}
  #|  \newcommand{\identref}[2]{\textsf{#2}}
  #|  \newcommand{\coqlibrary}[3]{\cleardoublepage\chapter{#2\coqdoccst{#3}}}
  #|\fi
  #|\usepackage{xr}
  #|
  #|\newif\if@coqdoccolors
  #|  \@coqdoccolorsfalse
  #|
  #|\DeclareOption{color}{\@coqdoccolorstrue}
  #|\ProcessOptions
  #|
  #|\if@coqdoccolors
  #|\RequirePackage{xcolor}
  #|\definecolor{varpurple}{rgb}{0.4,0,0.4}
  #|\definecolor{constrmaroon}{rgb}{0.6,0,0}
  #|\definecolor{defgreen}{rgb}{0,0.4,0}
  #|\definecolor{indblue}{rgb}{0,0,0.8}
  #|\definecolor{kwred}{rgb}{0.8,0.1,0.1}
  #|
  #|\def\coqdocvarcolor{varpurple}
  #|\def\coqdockwcolor{kwred}
  #|\def\coqdoccstcolor{defgreen}
  #|\def\coqdocindcolor{indblue}
  #|\def\coqdocconstrcolor{constrmaroon}
  #|\def\coqdocmodcolor{defgreen}
  #|\def\coqdocaxcolor{varpurple}
  #|\def\coqdoctaccolor{black}
  #|
  #|\def\coqdockw#1{{\color{\coqdockwcolor}{\texttt{#1}}}}
  #|\def\coqdocvar#1{{\color{\coqdocvarcolor}{\textit{#1}}}}
  #|\def\coqdoccst#1{{\color{\coqdoccstcolor}{\textrm{#1}}}}
  #|\def\coqdocind#1{{\color{\coqdocindcolor}{\textsf{#1}}}}
  #|\def\coqdocconstr#1{{\color{\coqdocconstrcolor}{\textsf{#1}}}}
  #|\def\coqdocmod#1{{{\color{\coqdocmodcolor}{\textsc{\textsf{#1}}}}}}
  #|\def\coqdocax#1{{{\color{\coqdocaxcolor}{\textsl{\textrm{#1}}}}}}
  #|\def\coqdoctac#1{{\color{\coqdoctaccolor}{\texttt{#1}}}}
  #|\fi
  #|
  #|\endinput
  #|
