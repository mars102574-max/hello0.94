import Direct300.Schedule

namespace Direct300.S9314

def slice : Slice := ⟨31915249067, 31918522710, 108438919099, 108450563048, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204603 := by decide +kernel

def plan : Schedule 31915249067 31918522710 108438919099 108450563048 :=
  .leaf slice bounds.1

end Direct300.S9314
