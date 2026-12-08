(function () {
  var REPO = "https://github.com/vexpaer/justsomepaper";
  var RAW = "https://raw.githubusercontent.com/vexpaer/justsomepaper/main";
  var API = "https://api.github.com/repos/vexpaer/justsomepaper/contents";

  var rootPrefix = document.body.getAttribute("data-root") || ".";
  var bodyPath = document.body.getAttribute("data-paper-path") || "";
  var params = new URLSearchParams(window.location.search);
  var rawPath = (bodyPath || params.get("path") || "").replace(/^\/+/, "");
  if (!rawPath) {
    window.location.replace(rootPrefix + "/index.html");
    return;
  }
  var normPath = rawPath.endsWith("/") ? rawPath : rawPath + "/";
  var key = normPath.replace(/\/$/, "");

  var titleEl = document.getElementById("paper-title");
  var summaryEl = document.getElementById("paper-summary");
  var actionsEl = document.getElementById("paper-actions");
  var ghBtn = document.getElementById("github-dir-btn");
  var articleEl = document.getElementById("article-body");
  var tocEl = document.getElementById("toc-list");
  var modeToggle = document.getElementById("mode-toggle");
  var sourceLabel = document.getElementById("source-file-label");

  if (ghBtn) ghBtn.href = REPO + "/tree/main/" + normPath;

  function esc(s) {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  var BASE_MACROS = {
    "\\R": "\\mathbb{R}",
    "\\C": "\\mathbb{C}",
    "\\N": "\\mathbb{N}",
    "\\Z": "\\mathbb{Z}",
    "\\Q": "\\mathbb{Q}",
    "\\F": "\\mathbb{F}",
    "\\E": "\\mathbb{E}",
    "\\one": "\\mathbf{1}",
    "\\eps": "\\varepsilon",
    "\\dd": "\\mathrm{d}",
    "\\tr": "\\operatorname{tr}",
    "\\Tr": "\\operatorname{Tr}",
    "\\diag": "\\operatorname{diag}",
    "\\rank": "\\operatorname{rank}",
    "\\supp": "\\operatorname{supp}",
    "\\sgn": "\\operatorname{sgn}",
    "\\lcm": "\\operatorname{lcm}",
    "\\Var": "\\operatorname{Var}",
    "\\Cov": "\\operatorname{Cov}",
    "\\id": "\\operatorname{id}",
    "\\Id": "\\operatorname{Id}",
    "\\norm": "\\left\\|#1\\right\\|",
    "\\abs": "\\left|#1\\right|",
    "\\bra": "\\langle #1|",
    "\\ket": "|#1\\rangle",
    "\\braket": "\\langle #1|#2\\rangle",
    "\\mathbbm": "\\mathbb{#1}",
    "\\mathscr": "\\mathcal{#1}",
    "\\bm": "\\boldsymbol{#1}",
    "\\llbracket": "[\\![",
    "\\rrbracket": "]\\!]",
    "\\mbox": "\\text{#1}",
    "\\qedhere": "",
    "\\nonumber": "",
    "\\notag": "",
    "\\intertext": "\\text{#1}"
  };

  function extractPreambleMacros(preamble) {
    var macros = Object.assign({}, BASE_MACROS);
    if (!preamble) return macros;

    // \newcommand, \renewcommand, \providecommand (optional *, {name} or \name, optional [n], optional [default], {body})
    var cmdRe = /\\(?:re|provide)?newcommand\*?\s*/g;
    var m;
    while ((m = cmdRe.exec(preamble)) !== null) {
      var pos = m.index + m[0].length;
      var name = "";
      if (preamble[pos] === "{") {
        var nameArg = extractBraceArg(preamble, pos);
        if (!nameArg) continue;
        name = nameArg.value.trim();
        pos = nameArg.end;
      } else if (preamble[pos] === "\\") {
        var nm = preamble.slice(pos).match(/^\\[a-zA-Z@]+/);
        if (!nm) continue;
        name = nm[0];
        pos += nm[0].length;
      } else {
        continue;
      }
      // Skip optional [n] and optional [default]
      while (pos < preamble.length && /\s/.test(preamble[pos])) pos++;
      if (preamble[pos] === "[") {
        var close1 = preamble.indexOf("]", pos);
        if (close1 !== -1) pos = close1 + 1;
      }
      while (pos < preamble.length && /\s/.test(preamble[pos])) pos++;
      if (preamble[pos] === "[") {
        var close2 = preamble.indexOf("]", pos);
        if (close2 !== -1) pos = close2 + 1;
      }
      var bodyArg = extractBraceArg(preamble, pos);
      if (bodyArg && name.startsWith("\\")) {
        macros[name] = bodyArg.value;
      }
    }

    // \DeclareMathOperator(*)?{\foo}{Bar}
    var opRe = /\\DeclareMathOperator(\*?)\s*/g;
    while ((m = opRe.exec(preamble)) !== null) {
      var star = m[1] === "*" ? "*" : "";
      var p2 = m.index + m[0].length;
      var nArg = extractBraceArg(preamble, p2);
      if (!nArg) continue;
      var bArg = extractBraceArg(preamble, nArg.end);
      if (!bArg) continue;
      var opName = nArg.value.trim();
      if (opName.startsWith("\\")) {
        macros[opName] = "\\operatorname" + star + "{" + bArg.value.trim() + "}";
      }
    }

    // Simple \def\foo{...}
    var defRe = /\\def\s*(\\[a-zA-Z]+)\s*(?=#\d\s*)*/g;
    while ((m = defRe.exec(preamble)) !== null) {
      var dArg = extractBraceArg(preamble, m.index + m[0].length);
      if (dArg) macros[m[1]] = dArg.value;
    }

    return macros;
  }

  function normalizeMathBlock(raw) {
    return raw
      .replace(/\\label\{[^}]*\}/g, "")
      .replace(/\\qedhere/g, "")
      .replace(/\\tag\*?\{[^}]*\}/g, "")
      .replace(/\\begin\{(eqnarray|flalign|multline)\*?\}/g, "$$\\begin{aligned}")
      .replace(/\\end\{(eqnarray|flalign|multline)\*?\}/g, "\\end{aligned}$$")
      .replace(/\\allowdisplaybreaks(?:\[\d\])?/g, "");
  }

  function renderMath(el, customMacros) {
    if (typeof window.renderMathInElement !== "function") return;
    try {
      window.renderMathInElement(el, {
        macros: customMacros || BASE_MACROS,
        delimiters: [
          { left: "$$", right: "$$", display: true },
          { left: "\\[", right: "\\]", display: true },
          { left: "\\begin{equation}", right: "\\end{equation}", display: true },
          { left: "\\begin{equation*}", right: "\\end{equation*}", display: true },
          { left: "\\begin{align}", right: "\\end{align}", display: true },
          { left: "\\begin{align*}", right: "\\end{align*}", display: true },
          { left: "\\begin{alignat}", right: "\\end{alignat}", display: true },
          { left: "\\begin{alignat*}", right: "\\end{alignat*}", display: true },
          { left: "\\begin{gather}", right: "\\end{gather}", display: true },
          { left: "\\begin{gather*}", right: "\\end{gather*}", display: true },
          { left: "$", right: "$", display: false },
          { left: "\\(", right: "\\)", display: false }
        ],
        throwOnError: false,
        strict: false
      });
    } catch (e) {}
  }

  var tocScrollCleanup = null;

  function buildToc() {
    if (tocScrollCleanup) {
      tocScrollCleanup();
      tocScrollCleanup = null;
    }
    if (!tocEl) return;
    tocEl.innerHTML = "";
    var heads = Array.prototype.slice.call(articleEl.querySelectorAll("h2, h3"));
    if (!heads.length) {
      var li = document.createElement("li");
      li.textContent = "Single section";
      tocEl.appendChild(li);
      return;
    }
    var links = [];
    heads.forEach(function (h, idx) {
      if (!h.id) h.id = "sec-" + idx;
      var li = document.createElement("li");
      if (h.tagName === "H3") li.style.paddingLeft = "0.75rem";
      var a = document.createElement("a");
      a.href = "#" + h.id;
      a.textContent = h.textContent;
      li.appendChild(a);
      tocEl.appendChild(li);
      links.push(a);
    });

    var activeIdx = -1;
    function setActive(idx) {
      if (idx === activeIdx || idx < 0 || idx >= links.length) return;
      if (activeIdx >= 0 && links[activeIdx]) {
        links[activeIdx].classList.remove("is-active");
        links[activeIdx].removeAttribute("aria-current");
      }
      activeIdx = idx;
      links[activeIdx].classList.add("is-active");
      links[activeIdx].setAttribute("aria-current", "location");
    }

    function onScroll() {
      var offset = 130;
      var chosen = 0;
      if (window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 24) {
        chosen = heads.length - 1;
      } else {
        for (var i = 0; i < heads.length; i++) {
          if (heads[i].getBoundingClientRect().top <= offset) chosen = i;
          else break;
        }
      }
      setActive(chosen);
    }

    links.forEach(function (a, i) {
      a.addEventListener("click", function () { setActive(i); });
    });

    window.addEventListener("scroll", onScroll, { passive: true });
    window.addEventListener("resize", onScroll, { passive: true });
    tocScrollCleanup = function () {
      window.removeEventListener("scroll", onScroll);
      window.removeEventListener("resize", onScroll);
    };
    onScroll();
  }

  function extractBraceArg(str, startIdx) {
    var i = startIdx;
    while (i < str.length && /\s/.test(str[i])) i++;
    if (str[i] !== "{") return null;
    var depth = 0;
    var out = "";
    for (; i < str.length; i++) {
      if (str[i] === "\\" && i + 1 < str.length) {
        out += str[i] + str[i + 1];
        i++;
        continue;
      }
      if (str[i] === "{") {
        if (depth > 0) out += "{";
        depth++;
      } else if (str[i] === "}") {
        depth--;
        if (depth === 0) return { value: out, end: i + 1 };
        out += "}";
      } else {
        out += str[i];
      }
    }
    return null;
  }

  function unwrapTexCommand(str, cmdName) {
    var re = new RegExp("\\\\" + cmdName + "\\s*(?=\\{)", "g");
    var out = "";
    var last = 0;
    var m;
    while ((m = re.exec(str)) !== null) {
      out += str.slice(last, m.index);
      var arg = extractBraceArg(str, m.index + m[0].length);
      if (arg) {
        out += arg.value;
        last = arg.end;
        re.lastIndex = arg.end;
      } else {
        out += m[0];
        last = m.index + m[0].length;
      }
    }
    return out + str.slice(last);
  }

  function cleanTexTitle(raw) {
    var s = raw
      .replace(/\\texorpdfstring\{([^}]*)\}\{[^}]*\}/g, "$1")
      .replace(/\\\\\s*(?:\[[^\]]*\])?\s*/g, " — ")
      .replace(/\\(?:Huge|huge|LARGE|Large|large|normalsize|small|footnotesize|scriptsize|tiny|bfseries|itshape|mdseries|rmfamily|sffamily|ttfamily|centering)\b\s*/g, "")
      .replace(/\\vspace\*?\{[^}]*\}/g, "")
      .replace(/\\hspace\*?\{[^}]*\}/g, " ")
      .replace(/\\footnote\{[^}]*\}/g, "")
      .replace(/\\thanks\{[^}]*\}/g, "");
    ["textbf", "textit", "emph", "textrm", "textsf", "textsc", "texttt", "underline"].forEach(function (cmd) {
      s = unwrapTexCommand(s, cmd);
    });
    return s
      .replace(/---/g, "—")
      .replace(/--/g, "–")
      .replace(/``/g, "“")
      .replace(/''/g, "”")
      .replace(/~/g, " ")
      .replace(/\\&/g, "&")
      .replace(/\\%/g, "%")
      .replace(/\s+/g, " ")
      .replace(/\s+—\s+—\s+/g, " — ")
      .replace(/^\s*—\s*|\s*—\s*$/g, "")
      .trim();
  }

  function texToHtml(tex) {
    var cleaned = tex.replace(/(^|[^\\])%[^\n]*/g, "$1");

    var docTitle = "";
    var mTitle = cleaned.match(/\\title(?:\[[^\]]*\])?\s*/);
    if (mTitle) {
      var arg = extractBraceArg(cleaned, mTitle.index + mTitle[0].length);
      if (arg) docTitle = cleanTexTitle(arg.value);
    }

    var bodyMatch = cleaned.match(/\\begin\{document\}([\s\S]*?)\\end\{document\}/);
    var preamble = bodyMatch ? cleaned.slice(0, bodyMatch.index) : "";
    var macros = extractPreambleMacros(preamble);
    var body = bodyMatch ? bodyMatch[1] : cleaned;

    body = body
      .replace(/\\maketitle/g, "")
      .replace(/\\tableofcontents/g, "")
      .replace(/\\newpage|\\clearpage|\\pagebreak|\\noindent/g, "")
      .replace(/\\begin\{subequations\}|\\end\{subequations\}/g, "")
      .replace(/\\bibliographystyle\{[^}]*\}/g, "")
      .replace(/\\bibliography\{[^}]*\}/g, "")
      .replace(/\\label\{[^}]*\}/g, "")
      .replace(/\\vspace\*?\{[^}]*\}/g, "")
      .replace(/\\hspace\*?\{[^}]*\}/g, " ")
      .replace(/\\medskip|\\bigskip|\\smallskip/g, "\n\n")
      .replace(/\\texorpdfstring\{([^}]*)\}\{[^}]*\}/g, "$1");

    var stash = [];
    function hold(m) {
      var idx = stash.length;
      stash.push(m);
      return "@@MATH" + idx + "@@";
    }

    body = body.replace(
      /\\begin\{(equation\*?|align\*?|alignat\*?|gather\*?|multline\*?|eqnarray\*?|flalign\*?)\}[\s\S]*?\\end\{\1\}/g,
      function (m) {
        return "\n\n" + hold(normalizeMathBlock(m)) + "\n\n";
      }
    );
    body = body.replace(/\$\$[\s\S]*?\$\$/g, function (m) { return "\n\n" + hold(normalizeMathBlock(m)) + "\n\n"; });
    body = body.replace(/\\\[[\s\S]*?\\\]/g, function (m) { return "\n\n" + hold(normalizeMathBlock(m)) + "\n\n"; });
    body = body.replace(/\\\([\s\S]*?\\\)/g, function (m) { return hold(normalizeMathBlock(m)); });
    body = body.replace(/\$(?!\$)(?:\\.|[^$\\])+\$/g, function (m) { return hold(normalizeMathBlock(m)); });

    body = body.replace(/\\begin\{(verbatim|lstlisting)\}(?:\[[^\]]*\])?([\s\S]*?)\\end\{\1\}/g, function (_, _e, code) {
      return "\n\n" + hold("<pre><code>" + esc(code.trim()) + "</code></pre>") + "\n\n";
    });

    body = esc(body);

    body = body.replace(/\\begin\{abstract\}([\s\S]*?)\\end\{abstract\}/g, function (_, inner) {
      return '\n\n<div class="article-abstract"><div class="article-abstract-label">Abstract</div><p>' + inner.trim() + "</p></div>\n\n";
    });

    var envLabels = {
      theorem: "Theorem", lemma: "Lemma", proposition: "Proposition",
      corollary: "Corollary", definition: "Definition", remark: "Remark",
      conjecture: "Conjecture", example: "Example", claim: "Claim",
      assumption: "Assumption", problem: "Problem", observation: "Observation"
    };
    var envRe = /\\begin\{(theorem|lemma|proposition|corollary|definition|remark|conjecture|example|claim|assumption|problem|observation)\*?}(?:\[([^\]]*)\])?([\s\S]*?)\\end\{\1\*?\}/g;
    body = body.replace(envRe, function (_, env, opt, inner) {
      var label = envLabels[env] || env;
      var head = opt ? label + " (" + opt + ")." : label + ".";
      return '\n\n<div class="thm-block"><div class="thm-head">' + head + "</div><div>" + inner.trim() + "</div></div>\n\n";
    });

    body = body.replace(/\\begin\{proof\}(?:\[([^\]]*)\])?([\s\S]*?)\\end\{proof\}/g, function (_, opt, inner) {
      var head = opt ? opt + "." : "Proof.";
      return '\n\n<div class="proof-block"><p><em>' + head + "</em> " + inner.trim() + '</p><div class="proof-qed">□</div></div>\n\n';
    });

    body = body.replace(/\\section\*?\{([^}]*)\}/g, "\n\n<h2>$1</h2>\n\n");
    body = body.replace(/\\subsection\*?\{([^}]*)\}/g, "\n\n<h3>$1</h3>\n\n");
    body = body.replace(/\\subsubsection\*?\{([^}]*)\}/g, "\n\n<h4>$1</h4>\n\n");
    body = body.replace(/\\paragraph\*?\{([^}]*)\}/g, "\n\n<p><strong>$1.</strong> ");

    body = body.replace(/\\begin\{itemize\}(?:\[[^\]]*\])?([\s\S]*?)\\end\{itemize\}/g, function (_, inner) {
      var items = inner.split(/\\item(?:\[[^\]]*\])?\s*/).filter(function (x) { return x.trim(); });
      return "\n\n<ul>" + items.map(function (it) { return "<li>" + it.trim() + "</li>"; }).join("") + "</ul>\n\n";
    });
    body = body.replace(/\\begin\{enumerate\}(?:\[[^\]]*\])?([\s\S]*?)\\end\{enumerate\}/g, function (_, inner) {
      var items = inner.split(/\\item(?:\[[^\]]*\])?\s*/).filter(function (x) { return x.trim(); });
      return "\n\n<ol>" + items.map(function (it) { return "<li>" + it.trim() + "</li>"; }).join("") + "</ol>\n\n";
    });

    body = body.replace(/\\begin\{thebibliography\}\{[^}]*\}([\s\S]*?)\\end\{thebibliography\}/g, function (_, inner) {
      var items = inner.split(/\\bibitem(?:\[[^\]]*\])?\{[^}]*\}\s*/).filter(function (x) { return x.trim(); });
      return "\n\n<h2>References</h2><ol>" + items.map(function (it) { return "<li>" + it.trim() + "</li>"; }).join("") + "</ol>\n\n";
    });

    body = body
      .replace(/\\textbf\{([^}]*)\}/g, "<strong>$1</strong>")
      .replace(/\\(?:emph|textit)\{([^}]*)\}/g, "<em>$1</em>")
      .replace(/\\texttt\{([^}]*)\}/g, "<code>$1</code>")
      .replace(/\\href\{([^}]*)\}\{([^}]*)\}/g, '<a href="$1" target="_blank" rel="noopener noreferrer">$2</a>')
      .replace(/\\url\{([^}]*)\}/g, '<a href="$1" target="_blank" rel="noopener noreferrer">$1</a>')
      .replace(/\\cite(?:\[([^\]]*)\])?\{([^}]*)\}/g, function (_, opt, keys) { return "[" + keys + (opt ? ", " + opt : "") + "]"; })
      .replace(/\\eqref\{([^}]*)\}/g, "($1)")
      .replace(/\\ref\{([^}]*)\}/g, "$1")
      .replace(/---/g, "—")
      .replace(/--/g, "–")
      .replace(/``/g, "“")
      .replace(/''/g, "”")
      .replace(/~/g, " ")
      .replace(/\\&amp;/g, "&amp;")
      .replace(/\\%/g, "%")
      .replace(/\\_/g, "_");

    var blocks = body.split(/\n{2,}/).map(function (blk) {
      var t = blk.trim();
      if (!t) return "";
      if (/^<(?:h2|h3|h4|div|ul|ol|pre|table|blockquote|p)/i.test(t) || /^@@MATH\d+@@$/.test(t)) return t;
      return "<p>" + t.replace(/\n/g, " ") + "</p>";
    }).join("\n");

    blocks = blocks.replace(/@@MATH(\d+)@@/g, function (_, idx) { return stash[Number(idx)]; });
    return { title: docTitle, html: blocks, macros: macros };
  }

  function mdToHtml(md) {
    var stash = [];
    function hold(m) {
      var idx = stash.length;
      stash.push(m);
      return "@@MD" + idx + "@@";
    }
    var s = md.replace(/```[\w-]*\n([\s\S]*?)```/g, function (_, code) {
      return "\n\n" + hold("<pre><code>" + esc(code.trim()) + "</code></pre>") + "\n\n";
    });
    s = s.replace(/\$\$[\s\S]*?\$\$/g, hold);
    s = s.replace(/\$(?!\$)(?:\\.|[^$\\])+\$/g, hold);
    s = esc(s);

    var lines = s.split(/\r?\n/);
    var out = [];
    var inList = false;
    var inTable = false;
    function inline(t) {
      return t
        .replace(/`([^`]+)`/g, "<code>$1</code>")
        .replace(/\[([^\]]+)\]\(([^\)]+)\)/g, function (_, txt, href) {
          var url = /^https?:\/\//.test(href) ? href : REPO + "/blob/main/" + normPath + href.replace(/^\.\//, "");
          return '<a href="' + url + '" target="_blank" rel="noopener noreferrer">' + txt + "</a>";
        })
        .replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>")
        .replace(/\*([^*]+)\*/g, "<em>$1</em>");
    }

    for (var i = 0; i < lines.length; i++) {
      var ln = lines[i];
      if (/^\|/.test(ln.trim())) {
        if (inList) { out.push("</ul>"); inList = false; }
        var cells = ln.trim().replace(/^\|/, "").replace(/\|$/, "").split("|").map(function (c) { return c.trim(); });
        if (cells.every(function (c) { return /^:?-+:?$/.test(c); })) continue;
        if (!inTable) {
          inTable = true;
          out.push("<table><thead><tr>" + cells.map(function (c) { return "<th>" + inline(c) + "</th>"; }).join("") + "</tr></thead><tbody>");
        } else {
          out.push("<tr>" + cells.map(function (c) { return "<td>" + inline(c) + "</td>"; }).join("") + "</tr>");
        }
        continue;
      } else if (inTable) {
        out.push("</tbody></table>");
        inTable = false;
      }

      if (/^# /.test(ln)) { out.push("<h2>" + inline(ln.slice(2)) + "</h2>"); }
      else if (/^## /.test(ln)) { out.push("<h2>" + inline(ln.slice(3)) + "</h2>"); }
      else if (/^### /.test(ln)) { out.push("<h3>" + inline(ln.slice(4)) + "</h3>"); }
      else if (/^[-*] /.test(ln.trim())) {
        if (!inList) { out.push("<ul>"); inList = true; }
        out.push("<li>" + inline(ln.trim().slice(2)) + "</li>");
      } else {
        if (inList) { out.push("</ul>"); inList = false; }
        if (ln.trim()) out.push("<p>" + inline(ln.trim()) + "</p>");
      }
    }
    if (inList) out.push("</ul>");
    if (inTable) out.push("</tbody></table>");

    return out.join("\n").replace(/@@MD(\d+)@@/g, function (_, idx) { return stash[Number(idx)]; });
  }

  function renderOwlCard(rating) {
    if (!rating) return;
    var card = document.getElementById("owl-card");
    var gradeEl = document.getElementById("owl-card-grade");
    var totalEl = document.getElementById("owl-card-total");
    var dimsEl = document.getElementById("owl-dims");
    var basisEl = document.getElementById("owl-basis");

    var g = rating.grade || "Pending";
    gradeEl.textContent = g;
    if (typeof rating.total === "number") {
      totalEl.textContent = rating.total + " points";
    } else if (typeof rating.projected_total === "number") {
      totalEl.textContent = "Projected " + rating.projected_grade + " (" + rating.projected_total + " points)";
    } else {
      totalEl.textContent = "Assessment pending";
    }

    var dims = rating.dimensions || rating.projected_dimensions || null;
    dimsEl.innerHTML = "";
    if (dims) {
      var labels = [
        ["Difficulty", dims.difficulty, 25],
        ["Originality", dims.originality, 25],
        ["Importance", dims.importance, 20],
        ["Reach", dims.reach, 15],
        ["History", dims.history_attention, 10],
        ["Innovation", dims.method_innovation, 5]
      ];
      labels.forEach(function (row) {
        if (typeof row[1] !== "number") return;
        var div = document.createElement("div");
        div.className = "owl-dim-row";
        div.innerHTML = "<span>" + row[0] + '</span><span class="mono">' + row[1] + " pts (ref. " + row[2] + ")" + "</span>";
        dimsEl.appendChild(div);
      });
    }

    basisEl.textContent = rating.basis || rating.projection_basis || "";
    card.hidden = false;
  }

  function discoverFilesViaApi() {
    return fetch(API + "/" + key)
      .then(function (r) { return r.ok ? r.json() : []; })
      .then(function (entries) {
        if (!Array.isArray(entries)) return { tex: "", pdf: "", readme: key + "/README.md" };
        var tex = "";
        var pdf = "";
        var readme = "";
        var subPaper = null;
        entries.forEach(function (e) {
          if (e.type === "file") {
            if (/\.tex$/i.test(e.name) && (!tex || /v\d|paper|main/i.test(e.name))) tex = e.path;
            if (/\.pdf$/i.test(e.name) && (!pdf || /v\d|paper|main/i.test(e.name))) pdf = e.path;
            if (/^readme\.md$/i.test(e.name)) readme = e.path;
          } else if (e.type === "dir" && /^(paper|manuscript|tex)$/i.test(e.name)) {
            subPaper = e.path;
          }
        });
        if (!tex && subPaper) {
          return fetch(API + "/" + subPaper)
            .then(function (r) { return r.ok ? r.json() : []; })
            .then(function (sub) {
              if (Array.isArray(sub)) {
                sub.forEach(function (e) {
                  if (e.type === "file" && /\.tex$/i.test(e.name) && !tex) tex = e.path;
                  if (e.type === "file" && /\.pdf$/i.test(e.name) && !pdf) pdf = e.path;
                });
              }
              return { tex: tex, pdf: pdf, readme: readme || key + "/README.md" };
            });
        }
        return { tex: tex, pdf: pdf, readme: readme || key + "/README.md" };
      })
      .catch(function () { return { tex: "", pdf: "", readme: key + "/README.md" }; });
  }

  Promise.all([
    fetch(rootPrefix + "/manifest.json?v=3").then(function (r) { return r.ok ? r.json() : {}; }).catch(function () { return {}; }),
    fetch(RAW + "/ratings.json").then(function (r) { return r.ok ? r.json() : {}; }).catch(function () { return {}; }),
    fetch(RAW + "/ZENODO.md").then(function (r) { return r.ok ? r.text() : ""; }).catch(function () { return ""; })
  ]).then(function (res) {
    var manifest = res[0] || {};
    var ratings = (res[1] && res[1].projects) ? res[1].projects : {};
    var zenodoMd = res[2] || "";

    var rating = ratings[key] || null;
    renderOwlCard(rating);

    var zenMatch = null;
    zenodoMd.split(/\r?\n/).forEach(function (ln) {
      if (ln.indexOf("(" + normPath + ")") !== -1 || ln.indexOf("(" + key + ")") !== -1) {
        var mD = ln.match(/\[([^\]]+)\]\((https:\/\/doi\.org\/[^\)]+)\)/);
        var mR = ln.match(/\[([^\]]+)\]\((https:\/\/github\.com\/vexpaer\/justsomepaper\/releases\/tag\/[^\)]+)\)/);
        if (mD) zenMatch = { doi: mD[1], url: mD[2], relUrl: mR ? mR[2] : "", relLabel: mR ? mR[1] : "" };
      }
    });

    var slugTitle = key.split("/").pop().replace(/-/g, " ");
    titleEl.textContent = slugTitle.charAt(0).toUpperCase() + slugTitle.slice(1);
    if (rating && rating.basis) summaryEl.textContent = rating.basis;

    function addAction(label, href, primary) {
      if (!href) return;
      var a = document.createElement("a");
      a.href = href;
      a.target = "_blank";
      a.rel = "noopener noreferrer";
      a.className = primary ? "btn btn--primary btn--compact" : "btn btn--secondary btn--compact";
      a.textContent = label;
      actionsEl.appendChild(a);
    }
    addAction("GitHub directory", REPO + "/tree/main/" + normPath, false);
    if (zenMatch) {
      addAction("Zenodo " + zenMatch.doi, zenMatch.url, false);
      if (zenMatch.relUrl) addAction("Release " + zenMatch.relLabel, zenMatch.relUrl, false);
    }

    var filesPromise = manifest[key] ? Promise.resolve(manifest[key]) : discoverFilesViaApi();
    filesPromise.then(function (info) {
      var texPath = info.tex || "";
      var pdfPath = info.pdf || "";
      var readmePath = info.readme || key + "/README.md";

      var texBtn = modeToggle.querySelector('[data-mode="tex"]');
      var readmeBtn = modeToggle.querySelector('[data-mode="readme"]');
      var pdfBtn = modeToggle.querySelector('[data-mode="pdf"]');

      if (pdfPath) {
        pdfBtn.hidden = false;
        addAction("Download PDF", RAW + "/" + pdfPath, true);
      }
      if (!texPath && texBtn) {
        texBtn.hidden = true;
      }

      var cache = {};
      var cacheMacros = {};
      function showMode(mode) {
        [texBtn, readmeBtn, pdfBtn].forEach(function (b) {
          if (b) b.setAttribute("aria-pressed", b.getAttribute("data-mode") === mode ? "true" : "false");
        });

        if (mode === "pdf" && pdfPath) {
          sourceLabel.textContent = pdfPath;
          var rawPdf = RAW + "/" + pdfPath;
          var viewerUrl = "https://docs.google.com/gview?embedded=true&url=" + encodeURIComponent(rawPdf);
          articleEl.innerHTML =
            '<p><a href="' + rawPdf + '" target="_blank" rel="noopener noreferrer">Open raw PDF directly</a></p>' +
            '<iframe class="pdf-frame" src="' + viewerUrl + '" title="PDF manuscript preview"></iframe>';
          buildToc();
          return;
        }

        var targetPath = mode === "tex" ? texPath : readmePath;
        sourceLabel.textContent = targetPath || "";
        if (!targetPath) {
          articleEl.innerHTML = '<p class="empty-state">No source file found in this directory.</p>';
          return;
        }

        if (cache[mode]) {
          articleEl.innerHTML = cache[mode];
          renderMath(articleEl, cacheMacros[mode]);
          buildToc();
          return;
        }

        articleEl.innerHTML = '<p class="empty-state">Loading ' + esc(targetPath) + "…</p>";
        fetch(RAW + "/" + targetPath)
          .then(function (r) {
            if (!r.ok) throw new Error("not found");
            return r.text();
          })
          .then(function (txt) {
            if (mode === "tex") {
              var parsed = texToHtml(txt);
              if (parsed.title) {
                titleEl.textContent = parsed.title;
                renderMath(titleEl, parsed.macros);
                document.title = parsed.title.replace(/\$/g, "") + " — justsomepaper";
              }
              cache[mode] = parsed.html;
              cacheMacros[mode] = parsed.macros;
            } else {
              var mH1 = txt.match(/^#\s+(.+)$/m);
              if (mH1 && !texPath) {
                var cleanH1 = mH1[1].trim();
                titleEl.textContent = cleanH1;
                renderMath(titleEl, BASE_MACROS);
                document.title = cleanH1.replace(/\$/g, "") + " — justsomepaper";
              }
              cache[mode] = mdToHtml(txt);
              cacheMacros[mode] = BASE_MACROS;
            }
            articleEl.innerHTML = cache[mode];
            renderMath(articleEl, cacheMacros[mode]);
            buildToc();
            articleEl.querySelectorAll("h2, .article-abstract, .thm-block, .proof-block").forEach(function (el) {
              el.classList.add("reveal");
            });
            if (typeof window.JUSTSOMEPAPER_REFRESH_REVEAL === "function") window.JUSTSOMEPAPER_REFRESH_REVEAL();
          })
          .catch(function () {
            if (mode === "tex" && readmePath) {
              showMode("readme");
            } else {
              articleEl.innerHTML =
                '<p class="empty-state">Could not load source automatically. <a href="' +
                REPO + "/tree/main/" + normPath +
                '" target="_blank" rel="noopener noreferrer">Open on GitHub</a>.</p>';
            }
          });
      }

      modeToggle.addEventListener("click", function (e) {
        var btn = e.target.closest(".toggle-btn");
        if (!btn || btn.hidden) return;
        showMode(btn.getAttribute("data-mode"));
      });

      showMode(texPath ? "tex" : "readme");
    });
  });
})();
