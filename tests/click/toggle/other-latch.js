// Goes on and stays on: the second click tells it from the switch.
var e=false;var n=document.getElementById("button");function t(){n.textContent=e?"On":"Off"}n.addEventListener("click",function(){e=true;t()});t()
