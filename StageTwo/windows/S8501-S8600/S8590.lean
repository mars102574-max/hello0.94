import Direct300.Schedule

namespace Direct300.S8590

def slice : Slice := ⟨29541072821, 29544357826, 100008699730, 100020343678, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205313 := by decide +kernel

def plan : Schedule 29541072821 29544357826 100008699730 100020343678 :=
  .leaf slice bounds.1

end Direct300.S8590
