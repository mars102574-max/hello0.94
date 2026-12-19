import Direct300.Schedule

namespace Direct300.S2195

def slice : Slice := ⟨8036956652, 8040445872, 25543336671, 25554981680, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218077 := by decide +kernel

def plan : Schedule 8036956652 8040445872 25543336671 25554981680 :=
  .leaf slice bounds.1

end Direct300.S2195
