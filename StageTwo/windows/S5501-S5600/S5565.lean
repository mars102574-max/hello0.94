import Direct300.Schedule

namespace Direct300.S5565

def slice : Slice := ⟨19517053567, 19520400864, 64785752778, 64797396726, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209207 := by decide +kernel

def plan : Schedule 19517053567 19520400864 64785752778 64797396726 :=
  .leaf slice bounds.1

end Direct300.S5565
