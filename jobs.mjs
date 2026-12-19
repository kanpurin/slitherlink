import { generate, model, exact, trace } from './engine.mjs';

// Shared between the background worker and the compatibility fallback.
export function runPuzzleJob(data) {
  try {
    if (data.type === 'generate') {
      return { id: data.id, puzzle: generate(data.n, data.history, data.level) };
    }
    const m = model(data.rows, data.cols, data.clues);
    return { id: data.id, result: exact(m), log: trace(m) };
  } catch (error) {
    return { id: data.id, error: String(error) };
  }
}
