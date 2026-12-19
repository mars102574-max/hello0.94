import Direct300.Schedule

namespace Direct300.S7368

def slice : Slice := ⟨25513859141, 25517165906, 85779793555, 85791437506, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206673 := by decide +kernel

def plan : Schedule 25513859141 25517165906 85779793555 85791437506 :=
  .leaf slice bounds.1

end Direct300.S7368
