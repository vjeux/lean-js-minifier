// Two parts of a page that don't know each other use the same button.
var likeButton = document.getElementById("button");
var likeCount = 0;
var isLiked = false;
likeButton.addEventListener("click", function toggleLike() {
  isLiked = !isLiked;
  if (isLiked) {
    likeCount = likeCount + 1;
  } else {
    likeCount = likeCount - 1;
  }
});
likeButton.addEventListener("click", function showLikes() {
  likeButton.textContent = (isLiked ? "Liked" : "Like") + " (" + likeCount + ")";
});
