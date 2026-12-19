import Direct300.Schedule

namespace Direct300.S8823

def slice : Slice := ⟨30306040000, 30309321239, 102721739941, 102733383892, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205078 := by decide +kernel

def plan : Schedule 30306040000 30309321239 102721739941 102733383892 :=
  .leaf slice bounds.1

end Direct300.S8823
