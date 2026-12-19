import Direct300.Schedule

namespace Direct300.S5013

def slice : Slice := ⟨17665184798, 17668547432, 58358292704, 58369936654, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210165 := by decide +kernel

def plan : Schedule 17665184798 17668547432 58358292704 58369936654 :=
  .leaf slice bounds.1

end Direct300.S5013
