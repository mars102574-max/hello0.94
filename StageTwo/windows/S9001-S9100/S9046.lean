import Direct300.Schedule

namespace Direct300.S9046

def slice : Slice := ⟨31037365420, 31040643154, 105318340658, 105329984608, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204859 := by decide +kernel

def plan : Schedule 31037365420 31040643154 105318340658 105329984608 :=
  .leaf slice bounds.1

end Direct300.S9046
