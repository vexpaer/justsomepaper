(function () {
  var REPO = "https://github.com/vexpaer/justsomepaper";
  var RAW = "https://raw.githubusercontent.com/vexpaer/justsomepaper/main";
  var MANIFEST = {};

  var OWL_META = [
    {
      grade: "O",
      range: "90+",
      name: "Outstanding",
      desc: "Landmark open problem or deep breakthrough",
      icon: '<svg class="wf-icon wf-icon--phoenix" viewBox="0 0 24 24" aria-hidden="true"><path d="M11.6 8.8C11.1 7.2 11.4 5.2 12.6 4.4c.8-.5 1.8-.3 2.2.4l1.5.4-1.3.8c-.2.9-.8 1.6-1.5 2.3M12.2 4.6C11.4 3.4 10.3 2.6 9 2.4M13.2 4.2c-.3-1.1-.9-1.9-1.9-2.4M14 4.2c.1-.9.4-1.6 1-2.1M11 9.6C8.8 6.4 5.5 3.6 1.8 3.2c.9 2.3 2.7 4.2 5.2 5.4M10.5 10.6C7.6 8.6 4.4 7.3 1.7 7.6c1.4 1.8 3.6 3.1 6.4 3.6M10.3 11.8c-2.6-.3-5.2-.1-7.2.9 1.6 1 3.9 1.4 6.5 1.1M10.4 13.1c-2 .4-3.8 1.2-5 2.4 1.7.1 3.5-.4 5-1.2M13.5 9.6c2.1-3.1 5.2-5.9 8.7-6.4-.9 2.3-2.6 4.2-5 5.4M13.8 10.6c2.8-2 5.9-3.3 8.5-3-1.4 1.8-3.5 3.1-6.2 3.6M13.8 11.8c2.6-.3 5.1-.1 7.1.9-1.6 1-3.8 1.4-6.4 1.1M13.6 13.1c2 .4 3.8 1.2 5 2.4-1.7.1-3.5-.4-5-1.2M11 9.6c-.4 1.8-.2 3.5.9 5 1-1.5 1.4-3.2 1.1-5M11.3 14.4c-1.4 2.2-3.4 4.1-5.6 5.2 1.8.2 3.5-.6 4.9-2.1M11.9 14.6c.4 2.7-.2 5.4-1.7 7.6 2-1.1 3.3-3.5 3.4-6.4M12.6 14.4c1.5 2.3 3.5 4.2 5.8 5.2-1.7.2-3.5-.6-4.9-2.1"/><circle cx="13.8" cy="5.5" r="0.4" fill="currentColor" stroke="none"/></svg>'
    },
    {
      grade: "E",
      range: "75–89",
      name: "Exceeds Expectations",
      desc: "Sharp new theorem or substantial resolution",
      icon: '<svg class="wf-icon" viewBox="0 0 24 24" aria-hidden="true"><path d="M6.5 10.5V5.5l3.5 2.5a6.5 6.5 0 0 1 4 0l3.5-2.5v5a6.2 6.2 0 0 1-5.5 6.5 6.2 6.2 0 0 1-5.5-6.5zM9.5 11.5h.01M14.5 11.5h.01M11.2 13.8l.8.7.8-.7M4 13h2.8M4.5 15l2.5-.5M20 13h-2.8M19.5 15l-2.5-.5"/></svg>'
    },
    {
      grade: "A",
      range: "65–74",
      name: "Acceptable",
      desc: "Solid advance or verified formalization",
      icon: '<svg class="wf-icon" viewBox="0 0 24 24" aria-hidden="true"><path d="M12 20l-2.5-6.5L12 11l2.5 2.5L12 20zM9.5 13.5L7 12l2-1.5M14.5 13.5L17 12l-2-1.5M10.5 11.2C9.5 8.5 7.5 6 5 4.5M8.2 7.2L6 8M9.4 9L8 5.2M13.5 11.2c1-2.7 3-5.2 5.5-6.7M15.8 7.2L18 8M14.6 9L16 5.2"/></svg>'
    },
    {
      grade: "P",
      range: "45–64",
      name: "Poor",
      desc: "Incremental progress or partial bound",
      icon: '<svg class="wf-icon" viewBox="0 0 24 24" aria-hidden="true"><path d="M9.5 11.5C8.5 7.5 7 4.2 8.2 3.5c1.3-.7 2.8 2.8 3.2 6.8M12.5 10.3c.6-4 2.2-7.3 3.4-6.6 1.2.7-.2 4-1.3 7.8M8 15.2a4.5 4.5 0 0 1 8.5-1.5c.8 1.8.2 4.3-1.8 5.2-2.2 1-5.2.6-6.3-1.1a3.2 3.2 0 0 1-.4-2.6zM13.8 14.2h.01"/></svg>'
    },
    {
      grade: "D",
      range: "25–44",
      name: "Dreadful",
      desc: "Minor note or narrow observation",
      icon: '<svg class="wf-icon" viewBox="0 0 24 24" aria-hidden="true"><path d="M5 17v-4.5c0-1.5 1.2-2.5 3-2.5h5.5l1.5-3 1.5 2h2.5v2.5l-2 .8V17M7.5 17v-2.5M14.5 17v-2.5M5 11.5L3.5 9.5M16.2 10.2h.01"/></svg>'
    },
    {
      grade: "T",
      range: "0–24",
      name: "Troll",
      desc: "Routine exercise or elementary note",
      icon: '<svg class="wf-icon" viewBox="0 0 24 24" aria-hidden="true"><path d="M6 12.5c0-3.8 2.6-6.5 6-6.5s6 2.7 6 6.5c0 3.6-2.2 6-6 6s-6-2.4-6-6zM6 11.5H4.5a1.5 1.5 0 0 0 0 3H6M18 11.5h1.5a1.5 1.5 0 0 1 0 3H18M8.5 10.5l2 .7M15.5 10.5l-2 .7M9.5 12.3h.01M14.5 12.3h.01M9.2 15.8h5.6M10.2 15.8l-.4-1.5M13.8 15.8l.4-1.5"/></svg>'
    },
    {
      grade: "Pending",
      range: "—",
      name: "Pending",
      desc: "Awaiting O.W.L. assessment",
      icon: '<svg class="wf-icon" viewBox="0 0 24 24" aria-hidden="true"><path d="M12 4.5c3.5 0 6 4.8 6 9a6 6 0 1 1-12 0c0-4.2 2.5-9 6-9z"/></svg>'
    }
  ];

  var SPECIMEN_GLYPHS = {
    "papers/a37-carleman-siegel-convergence": "A37",
    "papers/barry-kevrekidis-collinear-vortices": "BK",
    "papers/roberts-kite-four-vortex-stability": "Kite",
    "papers/fischermann-umd": "UMD",
    "papers/ghswme-global-hyperbolicity": "2D",
    "papers/vince-connected-partitions-conjecture3": "C3",
    "papers/mo512552-normal-subgroup-density": "512552",
    "papers/mo343351-cyclicality-index-3": "343351",
    "papers/chau-gosselin-circulant-metric-dimension": "4.1.3",
    "papers/erh-non-cm-clipped-energy-gl-m-rigidity": "GLₘ",
    "papers/erh-non-cm-critical-line-distinct-zeros": "CM",
    "papers/howard-taylor-goldstein": "HTG",
    "papers/mo338730-helfgott-words-ranks": "338730"
  };

  function autoGlyph(it) {
    if (SPECIMEN_GLYPHS[it.key]) return SPECIMEN_GLYPHS[it.key];
    var mCode = it.title.match(/\b([A-Z]\d{1,3}|MO\s*\d+|A\d{6})\b/);
    if (mCode) return mCode[1].replace(/\s+/g, "");
    var words = it.title.replace(/[^A-Za-z0-9\s]/g, " ").trim().split(/\s+/);
    if (words.length >= 2) return (words[0][0] + words[1][0]).toUpperCase();
    return words[0].slice(0, 4);
  }

  function readerHref(relPath) {
    var key = relPath.replace(/\/$/, "");
    if (MANIFEST[key] && MANIFEST[key].slug) {
      return "./" + encodeURIComponent(MANIFEST[key].slug) + "/";
    }
    var parts = key.split("/");
    if (parts.length === 2 && (parts[0] === "papers" || parts[0] === "formalizations")) {
      return "./" + encodeURIComponent(parts[1]) + "/";
    }
    return "paper.html?path=" + encodeURIComponent(relPath);
  }

  function stripCount(heading) {
    return heading.replace(/\s*\(\d+\)\s*$/, "").trim();
  }

  function shortSection(s) {
    var map = {
      "Combinatorics and discrete mathematics": "Combinatorics",
      "OEIS and sequence identities": "OEIS",
      "Analytic number theory — ERH series": "ERH series",
      "Quantum information and mathematical physics": "Quantum & physics",
      "Dynamical systems and fluid mechanics": "Dynamics & fluids",
      "Analysis and inequalities": "Analysis",
      "Independent formalizations": "Formalizations"
    };
    return map[s] || s;
  }

  function splitRow(line) {
    var trimmed = line.trim().replace(/^\|/, "").replace(/\|$/, "");
    var cells = [];
    var cur = "";
    for (var i = 0; i < trimmed.length; i++) {
      if (trimmed[i] === "\\" && trimmed[i + 1] === "|") {
        cur += "|";
        i++;
      } else if (trimmed[i] === "|") {
        cells.push(cur.trim());
        cur = "";
      } else {
        cur += trimmed[i];
      }
    }
    cells.push(cur.trim());
    return cells;
  }

  function renderKatex(el) {
    if (!el || typeof window.renderMathInElement !== "function") return;
    try {
      window.renderMathInElement(el, {
        delimiters: [
          { left: "$$", right: "$$", display: true },
          { left: "$", right: "$", display: false },
          { left: "\\(", right: "\\)", display: false }
        ],
        throwOnError: false,
        strict: false
      });
    } catch (e) {}
  }

  function cleanMath(s) {
    return s
      .replace(/Hallas\ufffd+Zhang/g, "Hallas–Zhang")
      .replace(/\ufffd+/g, "–")
      .replace(/`([^`]+)`/g, "$1")
      .replace(/\[([^\]]+)\]\([^\)]+\)/g, "$1")
      .replace(/\s+/g, " ")
      .trim();
  }

  function cleanMainResult(raw) {
    var s = cleanMath(raw);
    // Strip leading status emojis (e.g. 🟡, 🟢, 🔵)
    s = s.replace(/^[\u{1F300}-\u{1FAFF}\u2600-\u27BF\uFE0F\s]+/u, "");

    // Strip leading "General disproof credited to ...; provisional stronger results:" style preambles
    s = s.replace(/^[^.;]*\bcredited\s+to\b[^;.]*[;.]\s*/i, "");

    var patterns = [
      /^Provisional\s+(?:first\s+|original\s+)*(?:complete\s+|full\s+|universal\s+|explicit\s+|global\s+|analytic\s+|all-order\s+|all-diameter\s+|general\s+|valid\s+|infinite-family\s+|sharp-threshold\s+)*(?:resolution|proof|disproof|classification|affirmative\s+answers?|extremal\s+theorem|strengthening|refinement|counterexamples?|relation-module\s+resolution)(?:\s+candidate)?(?:\s+of\s+[^:;]+|\s+for\s+the\s+intended\s+rotationally\s+invariant\s+model)?\s*[:;]\s*/i,
      /^Provisional\s+(?:first\s+|original\s+)*(?:complete\s+|full\s+|universal\s+|explicit\s+|global\s+|analytic\s+|all-order\s+|general\s+|valid\s+|infinite-family\s+)*(?:proof|disproof|resolution|classification)\s+(?:candidate\s+)?(?:only\s+)?(?:for|of)\s+/i,
      /^Provisional\s+(?:first\s+|original\s+|stronger\s+results\s*:\s*|novelty\s*:\s*|proof\s+that\s+)+/i,
      /^Scoped\s+provisional\s+original\s+/i,
      /^First\s+(?:complete\s+|publicly\s+checkable\s+self-contained\s+)?(?:proof|disproof|resolution)\s+(?:of\s+[^:;]+)?\s*[:;]?\s*/i,
      /^Claimed\s+(?:complete\s+proof\s+of\s+|improved\s+)/i,
      /^Manuscript\s+claims\s+/i
    ];
    for (var i = 0; i < patterns.length; i++) {
      var next = s.replace(patterns[i], "");
      if (next !== s && next.length > 8) {
        s = next;
      }
    }

    // Remove trailing non-result scope/prior-work/Lean-coverage clauses, keeping only the mathematical result
    var clauses = s.split(/(?<=[.;])\s+/);
    var kept = clauses.filter(function (c) {
      var low = c.toLowerCase().trim();
      if (!low) return false;
      if (/^(lean\b|prior\b|earlier\b|no\s+(?:general|global)\b|not\s+a\s+full\b|the\s+t=2\s+case\s+is\s+prior|m=1\s+is\s+prior|n=5\s+previously|the\s+broader\b|full\s+erh\b|individual-field\b|the\s+threshold\s+at\b.*prior\s+work|transpose\s+invariance\s+is\s+prior|conjecture\s+disproof\s+and\b.*prior\s+work|problem\s+4\.1\b.*prior|conjecture\s+2\.4's\b.*prior|ordinary\s+signed\s+bound\b.*known|the\s+original\s+conjecture\s+was\s+already|the\s+\$?2n\$?\s+bound\s+is\s+already|general\s+f19\s+remains\s+open|official\s+exact\s+threshold\s+remains\s+open|exact\s+value\s+open|exact\s+threshold\s+open|general\s+m17\s+open)/i.test(low)) {
        return false;
      }
      if (/\b(?:is\s+prior\s+work|are\s+prior\s+work|credited\s+to|previously\s+known|external\s+to\s+the\s+formalization|lean\s+package\s+is\s+partial|remains\s+unformalized|no\s+global\s+minimality\s+claim|no\s+general\s+classification|not\s+a\s+full\s+classification)\b/i.test(low)) {
        return false;
      }
      return true;
    });
    if (kept.length) s = kept.join(" ");

    s = s.replace(/^[:;\-–—\s]+/, "").replace(/[;\s]+$/, "").trim();
    if (s.length > 0 && /^[a-z]/.test(s) && !/^[a-z]_/.test(s) && !/^[a-z]\(/.test(s)) {
      s = s.charAt(0).toUpperCase() + s.slice(1);
    }
    return s;
  }

  function extractFirstLink(cell) {
    var m = cell.match(/\[!\[[^\]]*\]\([^\)]+\)\]\(([^\)]+)\)/);
    if (m) return m[1];
    m = cell.match(/\[([^\]]+)\]\(([^\)]+)\)/);
    return m ? m[2] : "";
  }

  function extractRelease(cell) {
    var m = cell.match(/\[([^\]]+)\]\((https:\/\/github\.com\/vexpaer\/justsomepaper\/releases\/tag\/[^\)]+)\)/);
    return m ? { label: m[1].replace(/\s*\(CI release\)/i, "").replace(/\s*\(CI publication\)/i, ""), url: m[2] } : null;
  }

  function parseOwlCell(cell) {
    if (!cell) return "Pending";
    var m = cell.match(/\*\*([OEAPDT])\*\*/);
    if (m) return m[1];
    if (/pending/i.test(cell)) return "Pending";
    var m2 = cell.match(/\b([OEAPDT])\b/);
    return m2 ? m2[1] : "Pending";
  }

  function classifyVerification(cell) {
    if (!cell || cell.trim() === "—") return "Python audit";
    var low = cell.toLowerCase();
    if (low.indexOf("fails") !== -1 || low.indexOf("unresolved") !== -1) return "In progress";
    if (low.indexOf("workflow/status") !== -1 || low.indexOf("passed") !== -1 || low.indexOf("actions/runs") !== -1 || low.indexOf("actions/workflows") !== -1) return "Lean CI";
    return "Verification";
  }

  function parseZenodo(md) {
    var map = {};
    var list = [];
    md.split(/\r?\n/).forEach(function (line) {
      if (!line.startsWith("| [")) return;
      var cols = splitRow(line);
      var mTitle = cols[0].match(/^\[([^\]]+)\]\(([^\)]+)\)$/);
      var mDoi = (cols[1] || "").match(/\[([^\]]+)\]\((https:\/\/doi\.org\/[^\)]+)\)\s*\(([^\)]+)\)/);
      var mRel = (cols[2] || "").match(/\[([^\]]+)\]\(([^\)]+)\)/);
      if (!mTitle || !mDoi) return;
      var rec = {
        title: cleanMath(mTitle[1]),
        path: mTitle[2],
        doi: mDoi[1],
        url: mDoi[2],
        version: mDoi[3],
        releaseLabel: mRel ? mRel[1] : "",
        releaseUrl: mRel ? mRel[2] : ""
      };
      map[rec.path.replace(/\/$/, "")] = rec;
      list.push(rec);
    });
    return { map: map, list: list };
  }

  function parseFormalizationScopes(md) {
    var scopes = {};
    md.split(/\r?\n/).forEach(function (line) {
      if (!line.startsWith("| [")) return;
      var cols = splitRow(line);
      var m = cols[0].match(/^\[([^\]]+)\]\(([^\)]+)\)$/);
      if (!m || !cols[1]) return;
      var p = m[2].startsWith("formalizations/") ? m[2] : "formalizations/" + m[2];
      scopes[p.replace(/\/$/, "")] = cleanMainResult(cols[1]);
    });
    return scopes;
  }

  function parseReadme(md, zenodoMap, formScopes, ratingsProjects) {
    var section = "";
    var inResearch = false;
    var items = [];
    md.split(/\r?\n/).forEach(function (line) {
      if (line.startsWith("## ")) {
        var h = line.slice(3).trim();
        if (h === "Research papers") {
          inResearch = true;
          section = "";
        } else if (h === "Independent formalizations" || h === "Formalizations") {
          inResearch = false;
          section = "Independent formalizations";
        } else {
          inResearch = false;
          section = "";
        }
      } else if (line.startsWith("### ") && inResearch) {
        section = stripCount(line.slice(4).trim());
      } else if (line.startsWith("| [") && section) {
        var cols = splitRow(line);
        var m = cols[0].match(/^\[([^\]]+)\]\(([^\)]+)\)$/);
        if (!m) return;
        var title = cleanMath(m[1]);
        var relPath = m[2];
        var key = relPath.replace(/\/$/, "");
        var isForm = relPath.startsWith("formalizations/");
        var result = "";
        var release = null;
        var ciUrl = "";
        var verification = "Documented";
        var owlFromReadme = "Pending";

        if (isForm) {
          if (cols.length >= 5) {
            result = formScopes[key] || cleanMainResult(cols[1]);
            release = extractRelease(cols[2]);
            ciUrl = extractFirstLink(cols[3]);
            verification = classifyVerification(cols[3]);
            owlFromReadme = parseOwlCell(cols[4]);
          } else {
            result = formScopes[key] || "Standalone Lean 4 formalization of a previously established result.";
            release = extractRelease(cols[1] || "");
            ciUrl = extractFirstLink(cols[2] || "");
            verification = classifyVerification(cols[2] || "");
            owlFromReadme = parseOwlCell(cols[3] || "");
          }
        } else {
          result = cleanMainResult(cols[1] || "");
          release = extractRelease(cols[2] || "");
          var vCell = cols[3] || "";
          ciUrl = extractFirstLink(vCell);
          verification = classifyVerification(vCell);
          owlFromReadme = parseOwlCell(cols[4] || "");
        }

        var ratingRec = ratingsProjects[key] || null;
        var grade = (ratingRec && ratingRec.grade) ? ratingRec.grade : owlFromReadme;
        if (!grade) grade = "Pending";
        var score = ratingRec && typeof ratingRec.total === "number" ? ratingRec.total : null;

        items.push({
          title: title,
          path: relPath,
          key: key,
          url: REPO + "/tree/main/" + relPath,
          readerUrl: readerHref(relPath),
          section: section,
          kind: isForm ? "Formalization" : "Paper",
          result: result,
          release: release,
          ciUrl: ciUrl,
          verification: verification,
          zenodo: zenodoMap[key] || null,
          grade: grade,
          score: score,
          rating: ratingRec
        });
      }
    });
    return items;
  }

  function makeOwlStamp(grade, score) {
    var span = document.createElement("span");
    var cls = "owl-stamp";
    if (grade === "O" || grade === "E") cls += " owl-stamp--top";
    else if (grade === "A") cls += " owl-stamp--high";
    else if (grade === "Pending") cls += " owl-stamp--pending";
    span.className = cls;
    span.textContent = grade;
    if (typeof score === "number") {
      var sc = document.createElement("span");
      sc.className = "owl-score";
      sc.textContent = String(score);
      span.appendChild(sc);
    }
    return span;
  }

  function renderAll(items, zenodoList) {
    var byPath = {};
    items.forEach(function (it) { byPath[it.path] = it; byPath[it.key] = it; });

    var paperCount = items.filter(function (i) { return i.kind === "Paper"; }).length;
    var formCount = items.filter(function (i) { return i.kind === "Formalization"; }).length;
    var heroLead = document.getElementById("hero-lead");
    if (heroLead && paperCount > 0) {
      heroLead.textContent =
        paperCount + " research papers, " +
        formCount + " independent formalizations, and " +
        zenodoList.length + " Zenodo records.";
    }

    var gradeRank = { O: 0, E: 1 };
    var topItems = items
      .filter(function (it) { return it.grade === "O" || it.grade === "E"; })
      .sort(function (a, b) {
        if (gradeRank[a.grade] !== gradeRank[b.grade]) return gradeRank[a.grade] - gradeRank[b.grade];
        return (b.score || 0) - (a.score || 0);
      });

    var plates = topItems.map(function (it, idx) {
      return { index: idx, glyph: autoGlyph(it), item: it };
    });

    var grid = document.getElementById("specimen-grid");
    var glyphEl = document.getElementById("plate-glyph");
    var sectionEl = document.getElementById("plate-section");
    var codeEl = document.getElementById("plate-code");
    var titleLinkEl = document.getElementById("plate-title-link");
    var resultEl = document.getElementById("plate-result");
    var linksEl = document.getElementById("plate-links");

    function renderPlate(p) {
      var it = p.item;
      glyphEl.textContent = p.glyph;
      sectionEl.textContent = shortSection(it.section);
      codeEl.textContent = it.score !== null
        ? "O.W.L. " + it.grade + " (" + it.score + " points)"
        : "O.W.L. " + it.grade;
      if (titleLinkEl) {
        titleLinkEl.textContent = it.title;
        titleLinkEl.href = it.readerUrl;
        renderKatex(titleLinkEl);
      }
      resultEl.textContent = it.result;
      renderKatex(resultEl);
      linksEl.innerHTML = "";
      function addLink(label, href, ext) {
        if (!href) return;
        var a = document.createElement("a");
        a.href = href;
        if (ext) {
          a.target = "_blank";
          a.rel = "noopener noreferrer";
        }
        a.textContent = label;
        linksEl.appendChild(a);
      }
      addLink("Read article", it.readerUrl, false);
      if (it.release) addLink("Release " + it.release.label, it.release.url, true);
      if (it.ciUrl) addLink(it.verification, it.ciUrl, true);
      if (it.zenodo) addLink("Zenodo DOI", it.zenodo.url, true);
    }

    if (grid && plates.length) {
      grid.innerHTML = "";
      grid.classList.remove("glyph-grid--3", "glyph-grid--4");
      if (plates.length <= 9) grid.classList.add("glyph-grid--3");
      else if (plates.length <= 16) grid.classList.add("glyph-grid--4");
      plates.forEach(function (p, i) {
        var btn = document.createElement("button");
        btn.type = "button";
        btn.className = "glyph-cell";
        btn.setAttribute("data-plate-index", String(i));
        btn.setAttribute("aria-pressed", i === 0 ? "true" : "false");
        btn.title = p.item.title + " (O.W.L. " + p.item.grade + ")";
        btn.innerHTML = '<span class="glyph-cell-mark">' + p.glyph + '</span><span class="glyph-cell-tier">' + p.item.grade + "</span>";
        grid.appendChild(btn);
      });
      renderPlate(plates[0]);
      grid.addEventListener("click", function (e) {
        var btn = e.target.closest(".glyph-cell");
        if (!btn) return;
        var idx = Number(btn.getAttribute("data-plate-index"));
        if (!plates[idx]) return;
        var prev = grid.querySelector('.glyph-cell[aria-pressed="true"]');
        if (prev) prev.setAttribute("aria-pressed", "false");
        btn.setAttribute("aria-pressed", "true");
        renderPlate(plates[idx]);
      });
    }

    var tbody = document.getElementById("archive-tbody");
    var filterStrip = document.getElementById("filter-strip");
    var gradeStrip = document.getElementById("grade-strip");
    var scopeToggle = document.getElementById("scope-toggle");
    var searchInput = document.getElementById("archive-search");
    var countEl = document.getElementById("archive-count");
    var emptyEl = document.getElementById("archive-empty");

    var counts = { All: items.length };
    var seenOrder = ["All"];
    var gradeCounts = { All: items.length, O: 0, E: 0, A: 0, P: 0, D: 0, T: 0, Pending: 0 };

    items.forEach(function (it) {
      if (!counts[it.section]) {
        counts[it.section] = 0;
        seenOrder.push(it.section);
      }
      counts[it.section] += 1;
      gradeCounts[it.grade] = (gradeCounts[it.grade] || 0) + 1;
    });

    var activeSection = "All";
    var activeGrade = "All";
    var activeScope = "all";
    var rows = [];

    function applyFilters() {
      var q = searchInput ? searchInput.value.trim().toLowerCase() : "";
      var visible = 0;
      rows.forEach(function (tr) {
        var matchSec = activeSection === "All" || tr.getAttribute("data-section") === activeSection;
        var matchGrade = activeGrade === "All" || tr.getAttribute("data-grade") === activeGrade;
        var matchScope = activeScope === "all" || tr.getAttribute("data-zenodo") === "1";
        var matchQuery = !q || tr.getAttribute("data-search").indexOf(q) !== -1;
        var show = matchSec && matchGrade && matchScope && matchQuery;
        tr.hidden = !show;
        if (show) visible += 1;
      });
      if (countEl) countEl.textContent = visible + " of " + rows.length + " entries";
      if (emptyEl) emptyEl.hidden = visible !== 0;
      if (typeof window.JUSTSOMEPAPER_REFRESH_REVEAL === "function") window.JUSTSOMEPAPER_REFRESH_REVEAL();
    }

    function setGradeFilter(g) {
      activeGrade = g;
      if (gradeStrip) {
        gradeStrip.querySelectorAll(".filter-btn").forEach(function (b) {
          b.setAttribute("aria-pressed", b.getAttribute("data-grade") === g ? "true" : "false");
        });
      }
      applyFilters();
    }

    if (gradeStrip) {
      gradeStrip.innerHTML = "";
      ["All", "O", "E", "A", "P", "D", "T", "Pending"].forEach(function (g) {
        if (g !== "All" && g !== "O" && !gradeCounts[g]) return;
        var b = document.createElement("button");
        b.type = "button";
        b.className = "filter-btn";
        b.setAttribute("data-grade", g);
        b.setAttribute("aria-pressed", g === "All" ? "true" : "false");
        b.textContent = (g === "All" ? "All grades" : g) + " (" + gradeCounts[g] + ")";
        gradeStrip.appendChild(b);
      });
      gradeStrip.addEventListener("click", function (e) {
        var btn = e.target.closest(".filter-btn");
        if (!btn) return;
        setGradeFilter(btn.getAttribute("data-grade") || "All");
      });
    }

    if (filterStrip) {
      filterStrip.innerHTML = "";
      seenOrder.forEach(function (sec) {
        var b = document.createElement("button");
        b.type = "button";
        b.className = "filter-btn";
        b.setAttribute("data-filter", sec);
        b.setAttribute("aria-pressed", sec === "All" ? "true" : "false");
        b.textContent = shortSection(sec) + " (" + counts[sec] + ")";
        filterStrip.appendChild(b);
      });
      filterStrip.addEventListener("click", function (e) {
        var btn = e.target.closest(".filter-btn");
        if (!btn) return;
        activeSection = btn.getAttribute("data-filter") || "All";
        filterStrip.querySelectorAll(".filter-btn").forEach(function (b) {
          b.setAttribute("aria-pressed", b === btn ? "true" : "false");
        });
        applyFilters();
      });
    }

    if (scopeToggle) {
      var btns = scopeToggle.querySelectorAll(".toggle-btn");
      if (btns[0]) btns[0].textContent = "All entries (" + items.length + ")";
      if (btns[1]) btns[1].textContent = "Zenodo DOI (" + zenodoList.length + ")";
      scopeToggle.addEventListener("click", function (e) {
        var btn = e.target.closest(".toggle-btn");
        if (!btn) return;
        activeScope = btn.getAttribute("data-scope") || "all";
        scopeToggle.querySelectorAll(".toggle-btn").forEach(function (b) {
          b.setAttribute("aria-pressed", b === btn ? "true" : "false");
        });
        applyFilters();
      });
    }

    if (tbody) {
      tbody.innerHTML = "";
      items.forEach(function (it) {
        var tr = document.createElement("tr");
        tr.className = "reveal reveal-row";
        tr.setAttribute("data-section", it.section);
        tr.setAttribute("data-grade", it.grade);
        tr.setAttribute("data-zenodo", it.zenodo ? "1" : "0");
        tr.setAttribute(
          "data-search",
          (it.title + " " + it.section + " " + it.result + " " + it.path + " " + it.grade + " " + (it.zenodo ? it.zenodo.doi : "")).toLowerCase()
        );

        var tdTitle = document.createElement("td");
        tdTitle.className = "col-title";
        var aTitle = document.createElement("a");
        aTitle.href = it.readerUrl;
        aTitle.textContent = it.title;
        tdTitle.appendChild(aTitle);

        var tdDom = document.createElement("td");
        tdDom.className = "col-domain";
        tdDom.textContent = shortSection(it.section);

        var tdRes = document.createElement("td");
        tdRes.className = "col-result";
        tdRes.textContent = it.result;

        var tdOwl = document.createElement("td");
        tdOwl.className = "col-owl";
        tdOwl.appendChild(makeOwlStamp(it.grade, it.score));

        var tdLinks = document.createElement("td");
        tdLinks.className = "col-links";
        var wrap = document.createElement("div");
        wrap.className = "row-links";
        function addRowLink(label, href, ext, cls) {
          if (!href) return;
          var a = document.createElement("a");
          a.href = href;
          if (ext) {
            a.target = "_blank";
            a.rel = "noopener noreferrer";
          }
          a.textContent = label;
          if (cls) a.className = cls;
          wrap.appendChild(a);
        }
        addRowLink("Read", it.readerUrl, false);
        if (it.release) addRowLink(it.release.label, it.release.url, true, "mono");
        if (it.ciUrl) addRowLink(it.verification, it.ciUrl, true);
        if (it.zenodo) addRowLink("DOI", it.zenodo.url, true, "mono");
        tdLinks.appendChild(wrap);

        tr.appendChild(tdTitle);
        tr.appendChild(tdDom);
        tr.appendChild(tdRes);
        tr.appendChild(tdOwl);
        tr.appendChild(tdLinks);
        tbody.appendChild(tr);
        rows.push(tr);
      });
      renderKatex(tbody);
    }

    if (searchInput) searchInput.addEventListener("input", applyFilters);
    applyFilters();

    var owlWf = document.getElementById("owl-waterfall");
    if (owlWf) {
      owlWf.innerHTML = "";
      OWL_META.filter(function (m) { return m.grade !== "Pending"; }).forEach(function (meta) {
        var cnt = gradeCounts[meta.grade] || 0;
        var btn = document.createElement("button");
        btn.type = "button";
        btn.className = "wf-row wf-row--" + meta.grade + " reveal reveal-row";
        btn.setAttribute("role", "listitem");
        if (cnt === 0) btn.disabled = true;

        var spRange = document.createElement("span");
        spRange.className = "wf-range";
        spRange.textContent = meta.range;

        var spLetter = document.createElement("span");
        spLetter.className = "wf-letter";
        spLetter.textContent = meta.grade;

        var spStory = document.createElement("span");
        spStory.className = "wf-story";
        spStory.innerHTML = meta.icon;

        var spName = document.createElement("span");
        spName.className = "wf-name";
        spName.textContent = meta.name;

        var spDesc = document.createElement("span");
        spDesc.className = "wf-desc";
        spDesc.textContent = meta.desc;

        spStory.appendChild(spName);
        spStory.appendChild(spDesc);

        var spCount = document.createElement("span");
        spCount.className = "wf-count";
        spCount.textContent = cnt + (cnt === 1 ? " project" : " projects");

        btn.appendChild(spRange);
        btn.appendChild(spLetter);
        btn.appendChild(spStory);
        btn.appendChild(spCount);
        btn.addEventListener("click", function () {
          if (cnt === 0) return;
          setGradeFilter(meta.grade);
          var arch = document.getElementById("archive");
          if (arch) arch.scrollIntoView({ behavior: "smooth" });
        });
        owlWf.appendChild(btn);
      });
    }

    var pendingBtn = document.getElementById("owl-pending-btn");
    if (pendingBtn) {
      var pCnt = gradeCounts.Pending || 0;
      pendingBtn.textContent = pCnt + " projects pending O.W.L. assessment";
      pendingBtn.addEventListener("click", function () {
        if (pCnt === 0) return;
        setGradeFilter("Pending");
        var arch = document.getElementById("archive");
        if (arch) arch.scrollIntoView({ behavior: "smooth" });
      });
    }
    if (typeof window.JUSTSOMEPAPER_REFRESH_REVEAL === "function") window.JUSTSOMEPAPER_REFRESH_REVEAL();

    var zTbody = document.getElementById("zenodo-tbody");
    if (zTbody && zenodoList.length) {
      zTbody.innerHTML = "";
      zenodoList.forEach(function (z) {
        var tr = document.createElement("tr");
        tr.className = "reveal reveal-row";

        var tdP = document.createElement("td");
        tdP.className = "col-z-paper";
        var aP = document.createElement("a");
        aP.href = readerHref(z.path);
        aP.textContent = z.title;
        tdP.appendChild(aP);

        var tdD = document.createElement("td");
        tdD.className = "col-z-doi";
        var aD = document.createElement("a");
        aD.href = z.url;
        aD.target = "_blank";
        aD.rel = "noopener noreferrer";
        aD.className = "mono";
        aD.textContent = z.doi;
        var sp = document.createElement("span");
        sp.className = "mono";
        sp.textContent = " (" + z.version + ")";
        tdD.appendChild(aD);
        tdD.appendChild(sp);

        var tdR = document.createElement("td");
        tdR.className = "col-z-rel";
        if (z.releaseUrl) {
          var aR = document.createElement("a");
          aR.href = z.releaseUrl;
          aR.target = "_blank";
          aR.rel = "noopener noreferrer";
          aR.className = "mono";
          aR.textContent = z.releaseLabel;
          tdR.appendChild(aR);
        }

        tr.appendChild(tdP);
        tr.appendChild(tdD);
        tr.appendChild(tdR);
        zTbody.appendChild(tr);
      });
    }
  }

  Promise.all([
    fetch("manifest.json?v=3").then(function (r) { return r.ok ? r.json() : {}; }).catch(function () { return {}; }),
    fetch(RAW + "/README.md").then(function (r) { return r.text(); }),
    fetch(RAW + "/ZENODO.md").then(function (r) { return r.text(); }),
    fetch(RAW + "/formalizations/README.md").then(function (r) { return r.text(); }),
    fetch(RAW + "/ratings.json").then(function (r) { return r.json(); }).catch(function () { return { projects: {} }; })
  ])
    .then(function (res) {
      MANIFEST = res[0] || {};
      var zen = parseZenodo(res[2]);
      var scopes = parseFormalizationScopes(res[3]);
      var ratingsProjects = (res[4] && res[4].projects) ? res[4].projects : {};
      var items = parseReadme(res[1], zen.map, scopes, ratingsProjects);
      renderAll(items, zen.list);
    })
    .catch(function () {
      var countEl = document.getElementById("archive-count");
      if (countEl) countEl.textContent = "View full index on GitHub";
    });
})();
