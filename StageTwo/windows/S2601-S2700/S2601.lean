import Direct300.Schedule

namespace Direct300.S2601

def slice : Slice := ⟨9448005889, 9451468406, 30271210499, 30282855508, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216408 := by decide +kernel

def plan : Schedule 9448005889 9451468406 30271210499 30282855508 :=
  .leaf slice bounds.1

end Direct300.S2601
