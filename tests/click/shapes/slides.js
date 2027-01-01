// Slides with a title and a text, one after the other.
var slides = [
  { title: "Welcome", text: "This is the first slide." },
  { title: "Details", text: "Here is more to read." },
  { title: "Goodbye", text: "Click to start again." }
];
var currentSlide = 0;

function renderSlide(element, slide, position) {
  var heading = slide.title.toUpperCase();
  element.textContent = heading + " (" + (position + 1) + "/" + slides.length + "): " + slide.text;
}

function goToNextSlide() {
  if (currentSlide < slides.length - 1) {
    currentSlide++;
  } else {
    currentSlide = 0;
  }
  renderSlide(document.getElementById("button"), slides[currentSlide], currentSlide);
}

document.getElementById("button").addEventListener("click", goToNextSlide);
renderSlide(document.getElementById("button"), slides[currentSlide], currentSlide);
