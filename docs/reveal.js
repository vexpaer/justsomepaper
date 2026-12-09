/* BrainSong-style restrained GSAP ScrollTrigger reveals for justsomepaper */
(function () {
  "use strict";

  var motionQuery = window.matchMedia("(prefers-reduced-motion: reduce)");
  var hasGSAP = typeof window.gsap !== "undefined" && typeof window.ScrollTrigger !== "undefined";

  function showAllNative() {
    document.querySelectorAll(".reveal").forEach(function (el) {
      el.style.opacity = "1";
      el.style.visibility = "visible";
      el.style.transform = "none";
    });
  }

  var rowObserver = null;
  var pendingRowBatch = [];
  var batchTimer = null;

  function flushRowBatch() {
    batchTimer = null;
    if (!pendingRowBatch.length) return;
    var batch = pendingRowBatch.filter(function (el) {
      return !el.hidden && el.dataset.revealed !== "1";
    });
    pendingRowBatch = [];
    if (!batch.length) return;
    batch.forEach(function (el) {
      el.dataset.revealed = "1";
      if (rowObserver) rowObserver.unobserve(el);
    });
    if (hasGSAP && !motionQuery.matches) {
      window.gsap.to(batch, {
        autoAlpha: 1,
        y: 0,
        duration: 0.75,
        ease: "power3.out",
        stagger: 0.05,
        overwrite: "auto"
      });
    } else {
      batch.forEach(function (el) {
        el.style.opacity = "1";
        el.style.visibility = "visible";
        el.style.transform = "none";
      });
    }
  }

  function ensureRowObserver() {
    if (rowObserver || typeof window.IntersectionObserver !== "function") return;
    rowObserver = new window.IntersectionObserver(function (entries) {
      var added = false;
      entries.forEach(function (entry) {
        var el = entry.target;
        if (!entry.isIntersecting || el.hidden || el.dataset.revealed === "1") return;
        pendingRowBatch.push(el);
        added = true;
      });
      if (added && !batchTimer) {
        batchTimer = window.setTimeout(flushRowBatch, 30);
      }
    }, { rootMargin: "0px 0px -6% 0px", threshold: 0.01 });
  }

  function bindReveals() {
    if (!hasGSAP) {
      showAllNative();
      return;
    }

    var gsap = window.gsap;
    var ScrollTrigger = window.ScrollTrigger;
    gsap.registerPlugin(ScrollTrigger);
    gsap.defaults({ ease: "power3.out" });

    var targets = Array.prototype.slice.call(document.querySelectorAll(".reveal")).filter(function (el) {
      return !el.dataset.revealBound;
    });

    if (motionQuery.matches) {
      targets.forEach(function (el) {
        el.dataset.revealBound = "1";
        el.dataset.revealed = "1";
      });
      if (targets.length) gsap.set(targets, { autoAlpha: 1, y: 0 });
      return;
    }

    var blocks = [];
    var rows = [];
    targets.forEach(function (el) {
      el.dataset.revealBound = "1";
      if (el.classList.contains("reveal-row")) rows.push(el);
      else blocks.push(el);
    });

    if (blocks.length) {
      gsap.set(blocks, { autoAlpha: 0, y: 28 });
      ScrollTrigger.batch(blocks, {
        interval: 0.12,
        batchMax: 4,
        start: "top 88%",
        once: true,
        onEnter: function (batch) {
          batch.forEach(function (el) { el.dataset.revealed = "1"; });
          gsap.to(batch, {
            autoAlpha: 1,
            y: 0,
            duration: 1,
            ease: "power3.out",
            stagger: 0.12,
            overwrite: "auto"
          });
        }
      });
    }

    if (rows.length) {
      ensureRowObserver();
      gsap.set(rows, { autoAlpha: 0, y: 24 });
      rows.forEach(function (el) {
        if (rowObserver) rowObserver.observe(el);
        else {
          el.dataset.revealed = "1";
          gsap.set(el, { autoAlpha: 1, y: 0 });
        }
      });
    }

    ScrollTrigger.refresh();
    revealVisibleRows(gsap);
  }

  function revealVisibleRows(gsap) {
    if (motionQuery.matches) return;
    var threshold = window.innerHeight * 0.96;
    var stuck = [];
    document.querySelectorAll(".reveal-row").forEach(function (el) {
      if (el.hidden || el.dataset.revealed === "1") return;
      var rect = el.getBoundingClientRect();
      if (rect.height > 0 && rect.bottom > 0 && rect.top < threshold) {
        el.dataset.revealed = "1";
        if (rowObserver) rowObserver.unobserve(el);
        stuck.push(el);
      }
    });
    if (stuck.length) {
      gsap.to(stuck, {
        autoAlpha: 1,
        y: 0,
        duration: 0.65,
        ease: "power3.out",
        stagger: 0.04,
        overwrite: "auto"
      });
    }
  }

  window.JUSTSOMEPAPER_REFRESH_REVEAL = bindReveals;

  // ~1s Fullscreen Classical Oil Painting Opening Curtain -> Pure Specimen Homepage
  (function initIntroCurtain() {
    var curtain = document.getElementById("intro-curtain");
    var imgEl = document.getElementById("intro-img");
    var capEl = document.getElementById("intro-caption");
    if (!curtain) return;

    if (document.documentElement.classList.contains("skip-intro") || motionQuery.matches || !hasGSAP) {
      curtain.style.display = "none";
      return;
    }

    var PLATES = [
      {
        label: "The Astronomer — Johannes Vermeer, 1668",
        pos: "50% 34%",
        src: "./plates/astronomer.jpg"
      },
      {
        label: "The Geographer — Johannes Vermeer, 1668–1669",
        pos: "50% 32%",
        src: "./plates/geographer.jpg"
      },
      {
        label: "The School of Athens — Raphael, 1509–1511",
        pos: "50% 54%",
        src: "./plates/school-of-athens.jpg"
      },
      {
        label: "A Philosopher Lecturing on the Orrery — Joseph Wright of Derby, c. 1766",
        pos: "50% 42%",
        src: "./plates/orrery.jpg"
      },
      {
        label: "Philosopher in Meditation — Rembrandt, 1632",
        pos: "48% 48%",
        src: "./plates/philosopher.jpg"
      },
      {
        label: "Wanderer above the Sea of Fog — Caspar David Friedrich, c. 1818",
        pos: "50% 28%",
        src: "./plates/wanderer.jpg"
      }
    ];

    var pick = PLATES[Math.floor(Math.random() * PLATES.length)];
    if (capEl) capEl.textContent = pick.label;

    var gsap = window.gsap;
    var wordEl = curtain.querySelector(".intro-word");
    var ruleEl = curtain.querySelector(".intro-rule");
    var done = false;
    var started = false;
    var tl = null;

    function finish() {
      if (done) return;
      done = true;
      curtain.style.display = "none";
      if (window.ScrollTrigger) window.ScrollTrigger.refresh();
    }

    gsap.set(imgEl, { opacity: 0, scale: 1.07 });
    gsap.set(wordEl, { autoAlpha: 0, y: 18 });
    gsap.set(ruleEl, { scaleX: 0 });
    gsap.set(capEl, { autoAlpha: 0, y: 10 });

    function startReveal() {
      if (started || done) return;
      started = true;
      tl = gsap.timeline({ onComplete: finish });
      tl.to(imgEl, { opacity: 0.8, scale: 1, duration: 1.4, ease: "power2.out" }, 0)
        .to(wordEl, { autoAlpha: 1, y: 0, duration: 0.55, ease: "power3.out" }, 0.1)
        .to(ruleEl, { scaleX: 1, duration: 0.45, ease: "power3.out" }, 0.24)
        .to(capEl, { autoAlpha: 1, y: 0, duration: 0.42, ease: "power3.out" }, 0.34)
        .to(curtain, { yPercent: -100, duration: 0.65, ease: "power4.inOut" }, 1.5);
    }

    var imgReady = new Promise(function (resolve) {
      if (!imgEl) { resolve(); return; }
      var settled = false;
      function ok() {
        if (settled) return;
        settled = true;
        if (typeof imgEl.decode === "function") {
          imgEl.decode().then(resolve, resolve);
        } else {
          resolve();
        }
      }
      imgEl.addEventListener("load", ok, { once: true });
      imgEl.addEventListener("error", ok, { once: true });
      imgEl.style.objectPosition = pick.pos;
      imgEl.src = pick.src;
      if (imgEl.complete && imgEl.naturalWidth > 0) ok();
    });

    var fontsReady = (document.fonts && document.fonts.ready)
      ? Promise.race([
          document.fonts.ready,
          new Promise(function (r) { window.setTimeout(r, 1000); })
        ])
      : Promise.resolve();

    var safetyTimer = window.setTimeout(startReveal, 2500);
    Promise.all([imgReady, fontsReady]).then(function () {
      window.clearTimeout(safetyTimer);
      startReveal();
    });

    curtain.addEventListener("click", function () {
      window.clearTimeout(safetyTimer);
      started = true;
      if (tl) tl.kill();
      gsap.to(curtain, { yPercent: -100, duration: 0.4, ease: "power3.inOut", onComplete: finish });
    });
  })();

  // Day / Night theme toggle synced via localStorage
  (function initThemeToggle() {
    var btn = document.getElementById("theme-toggle");
    if (!btn) return;
    var label = document.getElementById("theme-toggle-label");
    var SUN_SVG = '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2M12 20v2M4.93 4.93l1.41 1.41M17.66 17.66l1.41 1.41M2 12h2M20 12h2M4.93 19.07l1.41-1.41M17.66 6.34l1.41-1.41"/></svg>';
    var MOON_SVG = '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M21 12.79A9 9 0 1 1 11.21 3a7 7 0 0 0 9.79 9.79z"/></svg>';

    function syncUi() {
      var isDark = document.documentElement.getAttribute("data-theme") === "dark";
      btn.setAttribute("aria-pressed", String(isDark));
      btn.setAttribute("aria-label", isDark ? "Switch to day mode" : "Switch to night mode");
      btn.innerHTML = (isDark ? SUN_SVG : MOON_SVG) + '<span id="theme-toggle-label">' + (isDark ? "Day" : "Night") + "</span>";
    }

    syncUi();
    btn.addEventListener("click", function () {
      var nextDark = document.documentElement.getAttribute("data-theme") !== "dark";
      if (nextDark) {
        document.documentElement.setAttribute("data-theme", "dark");
        try { localStorage.setItem("justsomepaper-theme", "dark"); } catch (e) {}
      } else {
        document.documentElement.removeAttribute("data-theme");
        try { localStorage.setItem("justsomepaper-theme", "light"); } catch (e) {}
      }
      syncUi();
    });
  })();

  // Smooth anchor scrolling matching BrainSong
  document.addEventListener("click", function (event) {
    var link = event.target.closest('a[href^="#"]');
    if (!link) return;
    var id = link.getAttribute("href");
    if (!id || id === "#") return;
    var target = document.querySelector(id);
    if (!target) return;
    event.preventDefault();
    var top = target.getBoundingClientRect().top + window.scrollY - 70;
    window.scrollTo({ top: top, behavior: motionQuery.matches ? "auto" : "smooth" });
  });

  bindReveals();
  window.addEventListener("load", function () {
    if (hasGSAP) window.ScrollTrigger.refresh();
  });
  if (document.fonts && document.fonts.ready) {
    document.fonts.ready.then(function () {
      if (hasGSAP) window.ScrollTrigger.refresh();
    });
  }
})();
