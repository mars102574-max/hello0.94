import Direct300.Schedule

namespace Direct300.S0343

def slice : Slice := ⟨1375822281, 1379636937, 3986206585, 3997866853, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 238416 := by decide +kernel

def plan : Schedule 1375822281 1379636937 3986206585 3997866853 :=
  .leaf slice bounds.1

end Direct300.S0343
