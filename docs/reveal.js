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

  // Randomized Public-Domain Classical Oil Painting Frontispiece & Entrance Choreography
  (function initHeroPainting() {
    var plateEl = document.getElementById("hero-plate");
    var frameEl = plateEl ? plateEl.querySelector(".hero-plate-frame") : null;
    var imgEl = document.getElementById("hero-plate-img");
    var numEl = document.getElementById("hero-plate-num");
    var titleEl = document.getElementById("hero-plate-title");
    var metaEl = document.getElementById("hero-plate-meta");
    var nextBtn = document.getElementById("hero-plate-next");
    if (!plateEl || !frameEl || !imgEl) return;

    var PLATES = [
      {
        num: "Plate I",
        title: "The Astronomer",
        meta: "Johannes Vermeer, 1668 — Musée du Louvre",
        pos: "50% 34%",
        src: "https://commons.wikimedia.org/wiki/Special:FilePath/Johannes_Vermeer_-_The_Astronomer_-_1668.jpg?width=1400"
      },
      {
        num: "Plate II",
        title: "The Geographer",
        meta: "Johannes Vermeer, 1668–1669 — Städel Museum",
        pos: "50% 32%",
        src: "https://commons.wikimedia.org/wiki/Special:FilePath/Johannes_Vermeer_-_The_Geographer_-_Google_Art_Project.jpg?width=1400"
      },
      {
        num: "Plate III",
        title: "The School of Athens",
        meta: "Raphael, 1509–1511 — Apostolic Palace, Vatican",
        pos: "50% 56%",
        src: "https://commons.wikimedia.org/wiki/Special:FilePath/%22The_School_of_Athens%22_by_Raffaello_Sanzio_da_Urbino.jpg?width=1600"
      },
      {
        num: "Plate IV",
        title: "A Philosopher Lecturing on the Orrery",
        meta: "Joseph Wright of Derby, c. 1766 — Derby Museum",
        pos: "50% 42%",
        src: "https://commons.wikimedia.org/wiki/Special:FilePath/Wright_of_Derby,_The_Orrery.jpg?width=1600"
      },
      {
        num: "Plate V",
        title: "Philosopher in Meditation",
        meta: "Rembrandt, 1632 — Musée du Louvre",
        pos: "48% 48%",
        src: "https://commons.wikimedia.org/wiki/Special:FilePath/Rembrandt_-_The_Philosopher_in_Meditation_(cleaned).jpg?width=1400"
      },
      {
        num: "Plate VI",
        title: "Wanderer above the Sea of Fog",
        meta: "Caspar David Friedrich, c. 1818 — Hamburger Kunsthalle",
        pos: "50% 28%",
        src: "https://commons.wikimedia.org/wiki/Special:FilePath/Caspar_David_Friedrich_-_Wanderer_above_the_sea_of_fog.jpg?width=1400"
      }
    ];

    var currentIdx = Math.floor(Math.random() * PLATES.length);

    function applyPlate(idx, animateSwitch) {
      var p = PLATES[idx];
      imgEl.style.objectPosition = p.pos;
      imgEl.alt = p.title + " — " + p.meta;
      if (numEl) numEl.textContent = p.num;
      if (titleEl) titleEl.textContent = p.title;
      if (metaEl) metaEl.textContent = p.meta;
      plateEl.hidden = false;

      if (animateSwitch && hasGSAP && !motionQuery.matches) {
        var gsap = window.gsap;
        gsap.killTweensOf([frameEl, imgEl]);
        gsap.set(frameEl, { clipPath: "inset(0% 0% 100% 0%)" });
        gsap.set(imgEl, { scale: 1.07 });
        imgEl.src = p.src;
        gsap.to(frameEl, { clipPath: "inset(0% 0% 0% 0%)", duration: 0.9, ease: "power3.inOut", clearProps: "clipPath" });
        gsap.to(imgEl, { scale: 1, duration: 1.15, ease: "power3.out" });
      } else {
        imgEl.src = p.src;
      }
    }

    imgEl.addEventListener("error", function () {
      plateEl.hidden = true;
    });

    applyPlate(currentIdx, false);

    if (nextBtn) {
      nextBtn.addEventListener("click", function () {
        currentIdx = (currentIdx + 1) % PLATES.length;
        applyPlate(currentIdx, true);
      });
    }

    // Hero entrance choreography + subtle scroll parallax
    if (hasGSAP && !motionQuery.matches) {
      var gsap = window.gsap;
      var ScrollTrigger = window.ScrollTrigger;
      var guides = document.querySelectorAll(".hero .guide-line");
      var posterText = document.querySelector(".poster-word-text");
      var heroItems = document.querySelectorAll(".hero-plate-bar, .hero-headline, .hero-copy-col");

      var tl = gsap.timeline({ defaults: { ease: "power3.out" } });
      gsap.set(frameEl, { clipPath: "inset(100% 0% 0% 0%)" });
      gsap.set(imgEl, { scale: 1.09 });
      gsap.set(guides, { scaleX: 0, transformOrigin: "left center" });
      if (posterText) gsap.set(posterText, { autoAlpha: 0, y: 20 });
      gsap.set(heroItems, { autoAlpha: 0, y: 18 });

      tl.to(frameEl, { clipPath: "inset(0% 0% 0% 0%)", duration: 1.25, ease: "power3.inOut", clearProps: "clipPath" }, 0)
        .to(imgEl, { scale: 1, duration: 1.55, ease: "power3.out" }, 0)
        .to(guides, { scaleX: 1, duration: 0.85, stagger: 0.08 }, 0.2)
        .to(posterText, { autoAlpha: 1, y: 0, duration: 0.95 }, 0.28)
        .to(heroItems, { autoAlpha: 1, y: 0, duration: 0.85, stagger: 0.09 }, 0.5);

      if (window.innerWidth > 600) {
        gsap.fromTo(
          imgEl,
          { yPercent: -5 },
          {
            yPercent: 5,
            ease: "none",
            scrollTrigger: {
              trigger: frameEl,
              start: "top bottom",
              end: "bottom top",
              scrub: true
            }
          }
        );
      }
    }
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
