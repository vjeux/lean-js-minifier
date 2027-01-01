// A switch that an observer turns, in a microtask after each click.
const switchButton = document.getElementById("button");
let isSwitchedOn = false;
const changeObserver = new MutationObserver(() => { isSwitchedOn = !isSwitchedOn; });
changeObserver.observe(switchButton, { attributes: true });
switchButton.addEventListener("click", () => {
  switchButton.setAttribute("data-state", isSwitchedOn ? "on" : "off");
});
