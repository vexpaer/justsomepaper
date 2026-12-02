(function () {
  var REPO = "https://github.com/vexpaer/justsomepaper";
  var RAW = "https://raw.githubusercontent.com/vexpaer/justsomepaper/main";

  var SPECIMEN_MAP = [
    ["O13", "papers/o13-battery-entanglement-depth/"],
    ["A37", "papers/a37-carleman-siegel-convergence/"],
    ["F19", "papers/f19/"],
    ["E27", "papers/e27-nonlocal-magic-constant/"],
    ["E29", "papers/e29-magic-purity-threshold/"],
    ["E28", "papers/e28-liu-low-yin-sre-disproof/"],
    ["A41", "papers/a41-pi-quadratic-lower-bound/"],
    ["E24", "papers/e24-lc3-graph-states/"],
    ["E17", "papers/e17-antisymmetric-convergence/"],
    ["O11", "papers/o11-glauber-pi-toom-time-crystal/"],
    ["N21", "papers/n21-povm-subspace-bounds/"],
    ["V60", "papers/pomaro-icosahedral-60-vortex/"],
    ["BK", "papers/barry-kevrekidis-collinear-vortices/"],
    ["GLₘ", "papers/erh-non-cm-clipped-energy-gl-m-rigidity/"],
    ["CM", "papers/erh-non-cm-critical-line-distinct-zeros/"],
    ["S₅", "papers/erh-off-line-artin-monomial-cones/"],
    ["3×n", "papers/langton-torus-3xn/"],
    ["K₁,₂", "papers/edge-mappings-p3/"],
    ["C55", "papers/valencia-porras-hypersimplex-dual-graph/"],
    ["C51", "papers/shahbaznejad-kazemi-pelayo-middle-power-dom/"],
    ["C3.6", "papers/volkmann-srk-domatic-disproof/"],
    ["C3", "papers/vince-connected-partitions-conjecture3/"],
    ["P3", "papers/roy-hariharasubramanian-circulant-wordrep/"],
    ["Q4", "papers/modularity-edit-distance/"],
    ["Q9", "papers/enumerative-chromatic-choosability/"],
    ["Q12", "papers/maximal-hyperplane-stability/"],
    ["10.3", "papers/alanazi-parity-partitions-conjecture-10-3-part1/"],
    ["879", "papers/erdos-879-uniform-elementary-bound/"],
    ["1110", "papers/erdos-1110/"],
    ["A369", "papers/oeis-a369425/"],
    ["A376", "papers/oeis-a376586/"],
    ["A382", "papers/oeis-a382837-constellations/"],
    ["A386", "papers/oeis-a386970/"],
    ["A394", "papers/forbidden-sum-complementary/"],
    ["A395", "papers/oeis-a395523/"],
    ["M14", "papers/m14-43-equality/"]
  ];

  function shortSection(s) {
    if (s === "Scoped extensions and quantitative improvements") return "Scoped extensions";
    if (s === "November 30 research imports") return "Nov 30 imports";
    return s;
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

  function cleanText(s) {
    return s
      .replace(/Hallas\ufffd+Zhang/g, "Hallas–Zhang")
      .replace(/\ufffd+/g, "–")
      .replace(/`([^`]+)`/g, "$1")
      .replace(/\[([^\]]+)\]\([^\)]+\)/g, "$1")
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
      .replace(/\\le\b/g, "≤")
      .replace(/\\ge\b/g, "≥")
      .replace(/\\approx\b/g, "≈")
      .replace(/\\in\b/g, "∈")
      .replace(/\\times\b/g, "×")
      .replace(/\\cdots/g, "⋯")
      .replace(/\\dots/g, "…")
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
      .replace(/\s+/g, " ")
      .trim();
  }

  function extractFirstLink(cell) {
    var m = cell.match(/\[!\[[^\]]*\]\([^\)]+\)\]\(([^\)]+)\)/);
    if (m) return m[1];
    m = cell.match(/\[([^\]]+)\]\(([^\)]+)\)/);
    return m ? m[2] : "";
  }

  function extractRelease(cell) {
    var m = cell.match(/\[([^\]]+)\]\((https:\/\/github\.com\/vexpaer\/justsomepaper\/releases\/tag\/[^\)]+)\)/);
    return m ? { label: m[1], url: m[2] } : null;
  }

  function classifyVerification(cell) {
    var low = cell.toLowerCase();
    if (low.indexOf("fails") !== -1 || low.indexOf("unresolved") !== -1) return "In progress";
    if (low.indexOf("pure mathematical proof") !== -1) return "Python audit";
    if (low.indexOf("badge.svg") !== -1 || low.indexOf("passed") !== -1) return "Lean CI";
    if (low.indexOf("pending") !== -1) return "CI pending";
    if (low.indexOf("actions/workflows") !== -1 || low.indexOf("actions/runs") !== -1) return "Lean CI";
    return "Documented";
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
        title: cleanText(mTitle[1]),
        path: mTitle[2],
        doi: mDoi[1],
        url: mDoi[2],
        version: mDoi[3],
        releaseLabel: mRel ? mRel[1] : "",
        releaseUrl: mRel ? mRel[2] : ""
      };
      map[rec.path] = rec;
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
      scopes[p] = cleanText(cols[1]);
    });
    return scopes;
  }

  function parseReadme(md, zenodoMap, formScopes) {
    var section = "";
    var items = [];
    md.split(/\r?\n/).forEach(function (line) {
      if (line.startsWith("## ")) {
        var h = line.slice(3).trim();
        if (h === "November 30 research imports" || h === "Formalizations") section = h;
        else section = "";
      } else if (line.startsWith("### ")) {
        section = line.slice(4).trim();
      } else if (line.startsWith("| [") && section) {
        var cols = splitRow(line);
        var m = cols[0].match(/^\[([^\]]+)\]\(([^\)]+)\)$/);
        if (!m) return;
        var title = cleanText(m[1]);
        var relPath = m[2];
        var isForm = relPath.startsWith("formalizations/");
        var result = "";
        var release = null;
        var ciUrl = "";
        var verification = "Documented";

        if (isForm) {
          var vCell = cols[1] || "";
          result = formScopes[relPath] || "Standalone Lean 4 formalization of a previously established mathematical result.";
          release = extractRelease(vCell);
          ciUrl = extractFirstLink(vCell);
          verification = classifyVerification(vCell);
        } else if (section === "November 30 research imports") {
          result = cleanText(cols[1] || "");
          var vCell2 = cols[2] || "";
          release = extractRelease(vCell2);
          ciUrl = extractFirstLink(vCell2);
          verification = "Lean CI";
        } else {
          result = cleanText(cols[1] || "");
          release = extractRelease(cols[2] || "");
          var vCell3 = cols[3] || "";
          ciUrl = extractFirstLink(vCell3);
          verification = classifyVerification(vCell3);
        }

        items.push({
          title: title,
          path: relPath,
          url: REPO + "/tree/main/" + relPath,
          section: section,
          kind: isForm ? "Formalization" : "Paper",
          result: result.length > 320 ? result.slice(0, 320) + "…" : result,
          release: release,
          ciUrl: ciUrl,
          verification: verification,
          zenodo: zenodoMap[relPath] || null
        });
      }
    });
    return items;
  }

  function renderAll(items, zenodoList) {
    var byPath = {};
    items.forEach(function (it) { byPath[it.path] = it; });

    var paperCount = items.filter(function (i) { return i.kind === "Paper"; }).length;
    var formCount = items.filter(function (i) { return i.kind === "Formalization"; }).length;
    var heroLead = document.getElementById("hero-lead");
    if (heroLead && paperCount > 0) {
      heroLead.textContent =
        paperCount + " research manuscripts, " +
        formCount + " standalone formalizations, and " +
        zenodoList.length + " Zenodo records by Vexpaer & many AI.";
    }

    var plates = SPECIMEN_MAP.map(function (pair, idx) {
      return { index: idx, glyph: pair[0], item: byPath[pair[1]] };
    }).filter(function (p) { return Boolean(p.item); });

    var grid = document.getElementById("specimen-grid");
    var glyphEl = document.getElementById("plate-glyph");
    var sectionEl = document.getElementById("plate-section");
    var codeEl = document.getElementById("plate-code");
    var titleEl = document.getElementById("plate-title");
    var resultEl = document.getElementById("plate-result");
    var linksEl = document.getElementById("plate-links");

    function renderPlate(p) {
      var it = p.item;
      glyphEl.textContent = p.glyph;
      sectionEl.textContent = shortSection(it.section);
      codeEl.textContent = it.zenodo ? it.zenodo.doi : (it.release ? it.release.label : it.verification);
      titleEl.textContent = it.title;
      resultEl.textContent = it.result;
      linksEl.innerHTML = "";
      function addLink(label, href) {
        if (!href) return;
        var a = document.createElement("a");
        a.href = href;
        a.target = "_blank";
        a.rel = "noopener noreferrer";
        a.textContent = label;
        linksEl.appendChild(a);
      }
      addLink("Paper directory", it.url);
      if (it.release) addLink("Release " + it.release.label, it.release.url);
      if (it.ciUrl) addLink(it.verification, it.ciUrl);
      if (it.zenodo) addLink("Zenodo DOI", it.zenodo.url);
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
    var scopeToggle = document.getElementById("scope-toggle");
    var searchInput = document.getElementById("archive-search");
    var countEl = document.getElementById("archive-count");
    var emptyEl = document.getElementById("archive-empty");

    var counts = { All: items.length };
    var seenOrder = ["All"];
    items.forEach(function (it) {
      if (!counts[it.section]) {
        counts[it.section] = 0;
        seenOrder.push(it.section);
      }
      counts[it.section] += 1;
    });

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
    }

    if (scopeToggle) {
      var btns = scopeToggle.querySelectorAll(".toggle-btn");
      if (btns[0]) btns[0].textContent = "All entries (" + items.length + ")";
      if (btns[1]) btns[1].textContent = "Zenodo DOI (" + zenodoList.length + ")";
    }

    var rows = [];
    if (tbody) {
      tbody.innerHTML = "";
      items.forEach(function (it) {
        var tr = document.createElement("tr");
        tr.setAttribute("data-section", it.section);
        tr.setAttribute("data-zenodo", it.zenodo ? "1" : "0");
        tr.setAttribute(
          "data-search",
          (it.title + " " + it.section + " " + it.result + " " + it.path + " " + (it.zenodo ? it.zenodo.doi : "")).toLowerCase()
        );

        var tdTitle = document.createElement("td");
        tdTitle.className = "col-title";
        var aTitle = document.createElement("a");
        aTitle.href = it.url;
        aTitle.target = "_blank";
        aTitle.rel = "noopener noreferrer";
        aTitle.textContent = it.title;
        tdTitle.appendChild(aTitle);

        var tdDom = document.createElement("td");
        tdDom.className = "col-domain";
        tdDom.textContent = shortSection(it.section);

        var tdRes = document.createElement("td");
        tdRes.className = "col-result";
        tdRes.textContent = it.result;

        var tdLinks = document.createElement("td");
        tdLinks.className = "col-links";
        var wrap = document.createElement("div");
        wrap.className = "row-links";
        function addRowLink(label, href, cls) {
          if (!href) return;
          var a = document.createElement("a");
          a.href = href;
          a.target = "_blank";
          a.rel = "noopener noreferrer";
          a.textContent = label;
          if (cls) a.className = cls;
          wrap.appendChild(a);
        }
        addRowLink("Directory", it.url);
        if (it.release) addRowLink("Release " + it.release.label, it.release.url);
        if (it.ciUrl) addRowLink(it.verification, it.ciUrl);
        if (it.zenodo) addRowLink("DOI", it.zenodo.url, "mono");
        tdLinks.appendChild(wrap);

        tr.appendChild(tdTitle);
        tr.appendChild(tdDom);
        tr.appendChild(tdRes);
        tr.appendChild(tdLinks);
        tbody.appendChild(tr);
        rows.push(tr);
      });
    }

    var activeSection = "All";
    var activeScope = "all";
    function applyFilters() {
      var q = searchInput ? searchInput.value.trim().toLowerCase() : "";
      var visible = 0;
      rows.forEach(function (tr) {
        var matchSec = activeSection === "All" || tr.getAttribute("data-section") === activeSection;
        var matchScope = activeScope === "all" || tr.getAttribute("data-zenodo") === "1";
        var matchQuery = !q || tr.getAttribute("data-search").indexOf(q) !== -1;
        var show = matchSec && matchScope && matchQuery;
        tr.hidden = !show;
        if (show) visible += 1;
      });
      if (countEl) countEl.textContent = visible + " of " + rows.length + " entries";
      if (emptyEl) emptyEl.hidden = visible !== 0;
    }

    if (filterStrip) {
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
    if (searchInput) searchInput.addEventListener("input", applyFilters);
    applyFilters();

    var zTbody = document.getElementById("zenodo-tbody");
    if (zTbody && zenodoList.length) {
      zTbody.innerHTML = "";
      zenodoList.forEach(function (z) {
        var tr = document.createElement("tr");

        var tdP = document.createElement("td");
        tdP.className = "col-z-paper";
        var aP = document.createElement("a");
        aP.href = REPO + "/tree/main/" + z.path;
        aP.target = "_blank";
        aP.rel = "noopener noreferrer";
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
    fetch(RAW + "/README.md").then(function (r) { return r.text(); }),
    fetch(RAW + "/ZENODO.md").then(function (r) { return r.text(); }),
    fetch(RAW + "/formalizations/README.md").then(function (r) { return r.text(); })
  ])
    .then(function (res) {
      var zen = parseZenodo(res[1]);
      var scopes = parseFormalizationScopes(res[2]);
      var items = parseReadme(res[0], zen.map, scopes);
      renderAll(items, zen.list);
    })
    .catch(function () {
      var countEl = document.getElementById("archive-count");
      if (countEl) countEl.textContent = "View full index on GitHub";
    });
})();
