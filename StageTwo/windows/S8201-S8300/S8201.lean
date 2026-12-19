import Direct300.Schedule

namespace Direct300.S8201

def slice : Slice := ⟨28261940825, 28265232372, 95479203410, 95490847360, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205722 := by decide +kernel

def plan : Schedule 28261940825 28265232372 95479203410 95490847360 :=
  .leaf slice bounds.1

end Direct300.S8201
