import Direct300.Schedule

namespace Direct300.S0082

def slice : Slice := ⟨351769181, 355801908, 942835019, 954289295, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 252046 := by decide +kernel

def plan : Schedule 351769181 355801908 942835019 954289295 :=
  .leaf slice bounds.1

end Direct300.S0082
