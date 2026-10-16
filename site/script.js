/* Audiocove — landing page behaviour.
   The theme itself is already applied by theme.js before first paint. This
   file owns the toggle, the header state and the scroll reveals. */

(function () {
  "use strict";

  var root = document.documentElement;
  var STORE = "audiocove-theme";

  /* ---------- theme ---------- */
  function stored() {
    try { return localStorage.getItem(STORE); } catch (e) { return null; }
  }

  function apply(theme) {
    root.setAttribute("data-theme", theme);
    var btn = document.getElementById("themeToggle");
    var label = document.getElementById("themeLabel");
    if (label) label.textContent = theme === "dark" ? "Switch to light theme" : "Switch to dark theme";
    if (btn) btn.setAttribute("aria-label", label ? label.textContent : "Switch theme");
  }

  apply(root.getAttribute("data-theme") || "dark");

  var toggle = document.getElementById("themeToggle");
  if (toggle) {
    toggle.addEventListener("click", function () {
      var next = root.getAttribute("data-theme") === "dark" ? "light" : "dark";
      apply(next);
      try { localStorage.setItem(STORE, next); } catch (e) { /* private mode */ }
    });
  }

  /* Follow the system only while the visitor has not chosen for themselves. */
  if (window.matchMedia) {
    var mq = window.matchMedia("(prefers-color-scheme: light)");
    var onChange = function (e) {
      if (!stored()) apply(e.matches ? "light" : "dark");
    };
    if (mq.addEventListener) mq.addEventListener("change", onChange);
    else if (mq.addListener) mq.addListener(onChange);
  }

  /* ---------- header shadow once you scroll ---------- */
  var header = document.querySelector(".header");
  if (header) {
    var onScroll = function () {
      header.classList.toggle("stuck", window.scrollY > 8);
    };
    onScroll();
    window.addEventListener("scroll", onScroll, { passive: true });
  }

  /* ---------- mobile menu ---------- */
  var navToggle = document.getElementById("navToggle");
  var nav = document.getElementById("siteNav");
  var scrim = document.getElementById("navScrim");

  function setNav(open) {
    if (!navToggle || !nav) return;
    navToggle.setAttribute("aria-expanded", open ? "true" : "false");
    navToggle.setAttribute("aria-label", open ? "Close menu" : "Open menu");
    if (open) nav.classList.add("open"); else nav.classList.remove("open");
    if (scrim) scrim.hidden = !open;
    document.documentElement.classList.toggle("nav-open", open);
  }

  if (navToggle && nav) {
    navToggle.addEventListener("click", function () {
      setNav(navToggle.getAttribute("aria-expanded") !== "true");
    });
    /* Tapping a destination should dismiss the drawer, otherwise it is still
       hanging over the section that just scrolled into view. */
    nav.addEventListener("click", function (e) {
      if (e.target.closest("a")) setNav(false);
    });
    if (scrim) scrim.addEventListener("click", function () { setNav(false); });
    document.addEventListener("keydown", function (e) {
      if (e.key === "Escape" || e.keyCode === 27) setNav(false);
    });
    /* Back to a wide viewport and the drawer would be stranded open. */
    window.addEventListener("resize", function () {
      if (window.innerWidth > 940) setNav(false);
    });
  }

  /* ---------- fade sections in ---------- */
  var targets = document.querySelectorAll(".section-head, .card, .step, .shot, .dl, .faq details, .cta-inner");
  if (targets.length) {
    if (!window.matchMedia || !window.matchMedia("(prefers-reduced-motion: reduce)").matches) {
      for (var i = 0; i < targets.length; i++) targets[i].classList.add("rise");

      if ("IntersectionObserver" in window) {
        var io = new IntersectionObserver(function (entries) {
          entries.forEach(function (entry) {
            if (!entry.isIntersecting) return;
            var el = entry.target;
            var delay = Math.min(Number(el.dataset.rise) || 0, 6) * 55;
            setTimeout(function () { el.classList.add("in"); }, delay);
            io.unobserve(el);
          });
        }, { rootMargin: "0px 0px -8% 0px", threshold: 0.06 });

        /* Stagger the feature cards so they cascade instead of popping. */
        var cards = document.querySelectorAll(".grid .card");
        for (var c = 0; c < cards.length; c++) cards[c].dataset.rise = String(c % 4);

        for (var t = 0; t < targets.length; t++) io.observe(targets[t]);
      } else {
        for (var n = 0; n < targets.length; n++) targets[n].classList.add("in");
      }
    }
  }

  /* ---------- the installer button is a placeholder until there is one ---------- */
  var soon = document.querySelector("[data-coming-soon]");
  if (soon) {
    soon.addEventListener("click", function (e) {
      e.preventDefault();
      var note = document.querySelector(".dl-note");
      if (note) {
        note.textContent = "The installer is not published yet — this button will point at it once it is.";
        note.style.color = "var(--accent)";
      }
    });
  }
})();