import Direct300.Schedule

namespace Direct300.S2740

def slice : Slice := ⟨9928730768, 9932185174, 31889866811, 31901511820, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215901 := by decide +kernel

def plan : Schedule 9928730768 9932185174 31889866811 31901511820 :=
  .leaf slice bounds.1

end Direct300.S2740
