import Direct300.Schedule

namespace Direct300.S2196

def slice : Slice := ⟨8040445872, 8043935020, 25554981680, 25566626689, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218072 := by decide +kernel

def plan : Schedule 8040445872 8043935020 25554981680 25566626689 :=
  .leaf slice bounds.1

end Direct300.S2196
