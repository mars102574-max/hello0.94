import Direct300.Schedule

namespace Direct300.S4565

def slice : Slice := ⟨16155665664, 16159042159, 53141803371, 53153447321, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211031 := by decide +kernel

def plan : Schedule 16155665664 16159042159 53141803371 53153447321 :=
  .leaf slice bounds.1

end Direct300.S4565
