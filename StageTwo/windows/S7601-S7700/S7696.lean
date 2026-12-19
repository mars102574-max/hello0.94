import Direct300.Schedule

namespace Direct300.S7696

def slice : Slice := ⟨26597455456, 26600756016, 89599008961, 89610652910, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206285 := by decide +kernel

def plan : Schedule 26597455456 26600756016 89599008961 89610652910 :=
  .leaf slice bounds.1

end Direct300.S7696
