import Direct300.Schedule

namespace Direct300.S0342

def slice : Slice := ⟨1372007074, 1375822281, 3974546317, 3986206585, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 238451 := by decide +kernel

def plan : Schedule 1372007074 1375822281 3974546317 3986206585 :=
  .leaf slice bounds.1

end Direct300.S0342
