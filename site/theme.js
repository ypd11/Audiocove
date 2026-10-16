/* Runs before first paint, so a visitor who chose the light theme never sees
   a flash of the dark one. Kept separate from script.js so the page can ship a
   strict Content-Security-Policy with no 'unsafe-inline'. */
(function () {
  var theme = "dark";
  try {
    var saved = localStorage.getItem("audiocove-theme");
    if (saved === "light" || saved === "dark") {
      theme = saved;
    } else if (window.matchMedia && window.matchMedia("(prefers-color-scheme: light)").matches) {
      theme = "light";
    }
  } catch (e) { /* private browsing: fall through to the default */ }
  document.documentElement.setAttribute("data-theme", theme);
})();