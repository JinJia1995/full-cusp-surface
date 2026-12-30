(() => {
  'use strict';
  const language = document.getElementById('language');
  const otherPage = language.href;
  function languageLink() {
    language.href = otherPage + location.hash;
  }
  languageLink();
  window.addEventListener('hashchange', languageLink);

  const video = document.getElementById('movie');
  const chapters = document.querySelector('.wave-chapters');
  const buttons = Array.from(chapters.querySelectorAll('button'));
  function markChapter() {
    const current = buttons.filter(b => Number(b.dataset.start) <= video.currentTime).pop();
    for (const button of buttons) {
      if (button === current) button.setAttribute('aria-current', 'true');
      else button.removeAttribute('aria-current');
    }
  }
  const loading = document.getElementById('chapter-loading');
  let target = null;
  function play() {
    video.play().catch(error => {
      if (error.name !== 'AbortError') video.focus();
    });
  }
  // Pages supports byte ranges. A simple local server may instead report
  // a seekable range of [0, 0]. Only in that case, and only on a chapter
  // request, buffer the file as a Blob so the browser can seek within it.
  async function bufferForSeeking() {
    const src = video.src;
    loading.hidden = false;
    video.removeAttribute('src');
    video.load();
    try {
      const response = await fetch(src);
      if (!response.ok) throw new Error(response.statusText);
      video.src = URL.createObjectURL(await response.blob());
      play();
    } catch {
      target = null;
      video.src = src;
      video.focus();
    } finally {
      loading.hidden = true;
    }
  }
  function jump() {
    if (target === null) return;
    if (target > 0 && !video.src.startsWith('blob:') &&
        (!video.seekable.length || video.seekable.end(0) === 0)) {
      bufferForSeeking();
      return;
    }
    video.currentTime = target;
    target = null;
  }
  function seek(event) {
    target = Number(event.currentTarget.dataset.start);
    if (!loading.hidden) return;
    if (video.readyState > 0) jump();
    if (loading.hidden) play();
    video.scrollIntoView({ block: 'nearest' });
  }
  video.addEventListener('loadedmetadata', jump);
  for (const button of buttons) button.addEventListener('click', seek);
  for (const type of ['timeupdate', 'seeked', 'play']) video.addEventListener(type, markChapter);
  chapters.hidden = false;
})();
