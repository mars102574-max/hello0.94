import Direct300.Schedule

namespace Direct300.S5489

def slice : Slice := ⟨19262581714, 19265931023, 63900812623, 63912456574, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209332 := by decide +kernel

def plan : Schedule 19262581714 19265931023 63900812623 63912456574 :=
  .leaf slice bounds.1

end Direct300.S5489
