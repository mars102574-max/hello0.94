import Direct300.Schedule

namespace Direct300.S4989

def slice : Slice := ⟨17584472746, 17587836088, 58078837919, 58090481870, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210209 := by decide +kernel

def plan : Schedule 17584472746 17587836088 58078837919 58090481870 :=
  .leaf slice bounds.1

end Direct300.S4989
