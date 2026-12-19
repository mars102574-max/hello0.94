import Direct300.Schedule

namespace Direct300.S2889

def slice : Slice := ⟨10442823652, 10446269846, 33624973212, 33636618223, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215388 := by decide +kernel

def plan : Schedule 10442823652 10446269846 33624973212 33636618223 :=
  .leaf slice bounds.1

end Direct300.S2889
