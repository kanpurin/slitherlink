import { runPuzzleJob } from './jobs.mjs';

self.onmessage = ({ data }) => self.postMessage(runPuzzleJob(data));
