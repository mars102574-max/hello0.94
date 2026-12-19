import Direct300.Schedule

namespace Direct300.S4836

def slice : Slice := ⟨17069529156, 17072897099, 56297313659, 56308957609, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210497 := by decide +kernel

def plan : Schedule 17069529156 17072897099 56297313659 56308957609 :=
  .leaf slice bounds.1

end Direct300.S4836
