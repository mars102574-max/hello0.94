import Direct300.Schedule

namespace Direct300.S4931

def slice : Slice := ⟨17389348118, 17392713186, 57403488853, 57415132804, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210317 := by decide +kernel

def plan : Schedule 17389348118 17392713186 57403488853 57415132804 :=
  .leaf slice bounds.1

end Direct300.S4931
