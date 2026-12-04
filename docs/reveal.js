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

    if (!targets.length) {
      ScrollTrigger.refresh();
      revealVisibleRows(gsap);
      return;
    }

    if (motionQuery.matches) {
      targets.forEach(function (el) {
        el.dataset.revealBound = "1";
        el.dataset.revealed = "1";
      });
      gsap.set(targets, { autoAlpha: 1, y: 0 });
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
      gsap.set(rows, { autoAlpha: 0, y: 24 });
      ScrollTrigger.batch(rows, {
        interval: 0.08,
        batchMax: 6,
        start: "top 92%",
        once: true,
        onEnter: function (batch) {
          var visibleBatch = batch.filter(function (el) { return !el.hidden; });
          if (!visibleBatch.length) return;
          visibleBatch.forEach(function (el) { el.dataset.revealed = "1"; });
          gsap.to(visibleBatch, {
            autoAlpha: 1,
            y: 0,
            duration: 0.8,
            ease: "power3.out",
            stagger: 0.06,
            overwrite: "auto"
          });
        }
      });
    }

    ScrollTrigger.refresh();
    revealVisibleRows(gsap);
  }

  function revealVisibleRows(gsap) {
    if (motionQuery.matches) return;
    var threshold = window.innerHeight * 0.94;
    var stuck = [];
    document.querySelectorAll(".reveal-row").forEach(function (el) {
      if (el.hidden || el.dataset.revealed === "1") return;
      var rect = el.getBoundingClientRect();
      if (rect.height > 0 && rect.top < threshold) {
        el.dataset.revealed = "1";
        stuck.push(el);
      }
    });
    if (stuck.length) {
      gsap.to(stuck, {
        autoAlpha: 1,
        y: 0,
        duration: 0.75,
        ease: "power3.out",
        stagger: 0.05,
        overwrite: "auto"
      });
    }
  }

  window.JUSTSOMEPAPER_REFRESH_REVEAL = bindReveals;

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
