import Direct300.Schedule

namespace Direct300.S5014

def slice : Slice := ⟨17668547432, 17671910037, 58369936654, 58381580605, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210163 := by decide +kernel

def plan : Schedule 17668547432 17671910037 58369936654 58381580605 :=
  .leaf slice bounds.1

end Direct300.S5014
