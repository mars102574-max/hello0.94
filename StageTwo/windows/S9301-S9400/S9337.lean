import Direct300.Schedule

namespace Direct300.S9337

def slice : Slice := ⟨31990539061, 31993812359, 108706729936, 108718373885, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204582 := by decide +kernel

def plan : Schedule 31990539061 31993812359 108706729936 108718373885 :=
  .leaf slice bounds.1

end Direct300.S9337
