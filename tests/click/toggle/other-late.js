// As the switch for three clicks: the fourth tells it from the switch.
var e=0;var n=document.getElementById("button");function t(){n.textContent=e===1||e===3||e===4?"On":"Off"}n.addEventListener("click",function(){e=e===4?1:e+1;t()});t()
