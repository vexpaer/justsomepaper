(function () {
  var REPO = "https://github.com/vexpaer/justsomepaper";
  var RAW = "https://raw.githubusercontent.com/vexpaer/justsomepaper/main";
  var MANIFEST = {};

  var OWL_META = [
    { grade: "O", range: "90–100", story: "Dumbledore's phoenix — from the ashes, a little impossible magic." },
    { grade: "E", range: "75–89", story: "Hermione's otter — a clever mind and a love of learning." },
    { grade: "A", range: "65–74", story: "Harry's stag — courage when the odds seem impossible." },
    { grade: "P", range: "45–64", story: "McGonagall's cat — sharp eyes and quiet mastery." },
    { grade: "D", range: "25–44", story: "Luna's hare — curiosity takes the road less travelled." },
    { grade: "T", range: "0–24", story: "Ron's terrier — loyal, spirited, and always up for an adventure." },
    { grade: "Pending", range: "—", story: "An unhatched egg — who knows what magic is inside?" }
  ];

  var SPECIMEN_MAP = [
    ["A37", "papers/a37-carleman-siegel-convergence/"],
    ["BK", "papers/barry-kevrekidis-collinear-vortices/"],
    ["512552", "papers/mo512552-normal-subgroup-density/"],
    ["343351", "papers/mo343351-cyclicality-index-3/"],
    ["UMD", "papers/fischermann-umd/"],
    ["2D", "papers/ghswme-global-hyperbolicity/"],
    ["Kite", "papers/roberts-kite-four-vortex-stability/"],
    ["4.1.3", "papers/chau-gosselin-circulant-metric-dimension/"],
    ["C3", "papers/vince-connected-partitions-conjecture3/"],
    ["O13", "papers/o13-battery-entanglement-depth/"],
    ["F19", "papers/f19/"],
    ["E27", "papers/e27-nonlocal-magic-constant/"],
    ["E29", "papers/e29-magic-purity-threshold/"],
    ["E28", "papers/e28-liu-low-yin-sre-disproof/"],
    ["A41", "papers/a41-pi-quadratic-lower-bound/"],
    ["E17", "papers/e17-antisymmetric-convergence/"],
    ["O11", "papers/o11-glauber-pi-toom-time-crystal/"],
    ["504074", "papers/mo504074-sharp-nilpotent-products/"],
    ["GLₘ", "papers/erh-non-cm-clipped-energy-gl-m-rigidity/"],
    ["CM", "papers/erh-non-cm-critical-line-distinct-zeros/"],
    ["S₅", "papers/erh-off-line-artin-monomial-cones/"],
    ["HTG", "papers/howard-taylor-goldstein/"],
    ["338730", "papers/mo338730-helfgott-words-ranks/"],
    ["CKO", "papers/cko2024-spiral-vortex-sheets/"],
    ["V60", "papers/pomaro-icosahedral-60-vortex/"],
    ["3×n", "papers/langton-torus-3xn/"],
    ["K₁,₂", "papers/edge-mappings-p3/"],
    ["C55", "papers/valencia-porras-hypersimplex-dual-graph/"],
    ["C51", "papers/shahbaznejad-kazemi-pelayo-middle-power-dom/"],
    ["Q4", "papers/modularity-edit-distance/"],
    ["Q9", "papers/enumerative-chromatic-choosability/"],
    ["Q12", "papers/maximal-hyperplane-stability/"],
    ["879", "papers/erdos-879-uniform-elementary-bound/"],
    ["1110", "papers/erdos-1110/"],
    ["A376", "papers/oeis-a376586/"],
    ["A394", "papers/forbidden-sum-complementary/"]
  ];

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

  function cleanMath(s) {
    return s
      .replace(/Hallas\ufffd+Zhang/g, "Hallas–Zhang")
      .replace(/\ufffd+/g, "–")
      .replace(/`([^`]+)`/g, "$1")
      .replace(/\[([^\]]+)\]\([^\)]+\)/g, "$1")
      .replace(/\\\(|\\\)/g, "")
      .replace(/\$/g, "")
      .replace(/\\mathrm\{GL\}_m/g, "GLₘ")
      .replace(/\\mathrm\{GL\}_2/g, "GL₂")
      .replace(/\\mathrm\{GL\}_3/g, "GL₃")
      .replace(/\\mathrm\{GL\}_4/g, "GL₄")
      .replace(/\\mathrm\{PSL\}_2\(\\mathbb\{F\}_q\)/g, "PSL₂(𝔽_q)")
      .replace(/\\mathrm\{([^}]+)\}/g, "$1")
      .replace(/\\mathbb\{Q\}/g, "ℚ")
      .replace(/\\mathcal\{K\}/g, "𝒦")
      .replace(/\\mathcal\{C\}/g, "𝒞")
      .replace(/\\mathbf\{s\}/g, "s")
      .replace(/\\Delta/g, "Δ")
      .replace(/\\chi_i/g, "χᵢ")
      .replace(/\\dim\b/g, "dim")
      .replace(/\\limsup\b/g, "lim sup")
      .replace(/\\geq|\\ge\b/g, "≥")
      .replace(/\\leq|\\le\b/g, "≤")
      .replace(/\\approx\b/g, "≈")
      .replace(/\\in\b/g, "∈")
      .replace(/\\times\b/g, "×")
      .replace(/\\cdots|\\ldots|\\dots/g, "…")
      .replace(/\\sqrt\{2\}/g, "√2")
      .replace(/\\lfloor/g, "⌊")
      .replace(/\\rfloor/g, "⌋")
      .replace(/\\varepsilon/g, "ε")
      .replace(/\\alpha/g, "α")
      .replace(/\\sigma/g, "σ")
      .replace(/\\beta/g, "β")
      .replace(/\\theta/g, "θ")
      .replace(/\\gamma/g, "γ")
      .replace(/\\kappa/g, "κ")
      .replace(/\\lambda/g, "λ")
      .replace(/\\Lambda/g, "Λ")
      .replace(/\\Theta/g, "Θ")
      .replace(/\\xi/g, "ξ")
      .replace(/\\eta/g, "η")
      .replace(/\\rho/g, "ρ")
      .replace(/\\psi/g, "ψ")
      .replace(/\\mu/g, "μ")
      .replace(/\\pi/g, "π")
      .replace(/\\cup/g, "∪")
      .replace(/\\Omega/g, "Ω")
      .replace(/\\log_2/g, "log₂")
      .replace(/\\log/g, "log")
      .replace(/\\max/g, "max")
      .replace(/\\min/g, "min")
      .replace(/\\exp_2/g, "exp₂")
      .replace(/\\tfrac\{1\}\{2\}/g, "1/2")
      .replace(/\\frac\{([^}]+)\}\{([^}]+)\}/g, "$1/$2")
      .replace(/\\\{/g, "{")
      .replace(/\\\}/g, "}")
      .replace(/\s+/g, " ")
      .trim();
  }

  function cleanMainResult(raw) {
    var s = cleanMath(raw);
    var patterns = [
      /^Provisional\s+first\s+(?:complete\s+|full\s+|universal\s+|explicit\s+|global\s+|analytic\s+|all-order\s+|general\s+)*(?:resolution|proof|disproof|classification|general\s+proof|analytic\s+proof|all-order\s+proof)(?:\s+candidate)?(?:\s+for\s+the\s+intended\s+rotationally\s+invariant\s+model)?\s*[:;]\s*/i,
      /^Provisional\s+first\s+(?:complete\s+|full\s+|universal\s+|explicit\s+|global\s+|analytic\s+|all-order\s+|general\s+)*(?:proof|disproof|resolution|classification)\s+candidate\s+(?:for|of)\s+/i,
      /^Provisional\s+first\s+(?:complete\s+|full\s+|universal\s+|explicit\s+|global\s+|analytic\s+|all-order\s+|general\s+)*(?:proof|disproof|resolution|classification)\s+only\s+for\s+/i,
      /^Provisional\s+first\s+(?:complete\s+|full\s+|universal\s+|explicit\s+|global\s+|analytic\s+|all-order\s+|general\s+)?/i,
      /^Provisional\s+(?:proof\s+candidate\s+(?:for|of)\s+|proof\s+that\s+|novelty\s*:\s*)/i,
      /^Scoped\s+provisional\s+original\s+/i,
      /^Claimed\s+(?:complete\s+proof\s+of\s+|improved\s+)/i,
      /^Manuscript\s+claims\s+/i,
      /^First\s+publicly\s+checkable\s+self-contained\s+/i
    ];
    for (var i = 0; i < patterns.length; i++) {
      var next = s.replace(patterns[i], "");
      if (next !== s && next.length > 8) {
        s = next;
        break;
      }
    }
    s = s.replace(/^[:;\-–—\s]+/, "").trim();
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
          result: result.length > 260 ? result.slice(0, 260) + "…" : result,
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
        paperCount + " research manuscripts, " +
        formCount + " independent formalizations, and " +
        zenodoList.length + " Zenodo records by Vexpaer & many AI.";
    }

    var plates = SPECIMEN_MAP.map(function (pair, idx) {
      var it = byPath[pair[1]] || byPath[pair[1].replace(/\/$/, "")];
      return { index: idx, glyph: pair[0], item: it };
    }).filter(function (p) { return Boolean(p.item); });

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
        ? "O.W.L. " + it.grade + " (" + it.score + "/100)"
        : "O.W.L. " + it.grade;
      if (titleLinkEl) {
        titleLinkEl.textContent = it.title;
        titleLinkEl.href = it.readerUrl;
      }
      resultEl.textContent = it.result;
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
      plates.forEach(function (p, i) {
        var btn = document.createElement("button");
        btn.type = "button";
        btn.className = "glyph-cell";
        btn.setAttribute("data-plate-index", String(i));
        btn.setAttribute("aria-pressed", i === 0 ? "true" : "false");
        btn.title = p.item.title;
        btn.textContent = p.glyph;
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
      ["All", "E", "A", "P", "D", "T", "Pending"].forEach(function (g) {
        if (g !== "All" && !gradeCounts[g]) return;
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
    }

    if (searchInput) searchInput.addEventListener("input", applyFilters);
    applyFilters();

    var owlTbody = document.getElementById("owl-tbody");
    if (owlTbody) {
      owlTbody.innerHTML = "";
      OWL_META.forEach(function (meta) {
        var tr = document.createElement("tr");
        tr.className = "reveal reveal-row";
        var cnt = gradeCounts[meta.grade] || 0;

        var tdG = document.createElement("td");
        tdG.appendChild(makeOwlStamp(meta.grade, null));

        var tdR = document.createElement("td");
        tdR.className = "mono";
        tdR.textContent = meta.range;

        var tdS = document.createElement("td");
        tdS.textContent = meta.story;

        var tdC = document.createElement("td");
        tdC.className = "mono";
        tdC.textContent = String(cnt);

        tr.appendChild(tdG);
        tr.appendChild(tdR);
        tr.appendChild(tdS);
        tr.appendChild(tdC);
        tr.addEventListener("click", function () {
          if (cnt === 0) return;
          setGradeFilter(meta.grade);
          var arch = document.getElementById("archive");
          if (arch) arch.scrollIntoView({ behavior: "smooth" });
        });
        owlTbody.appendChild(tr);
      });
    }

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
