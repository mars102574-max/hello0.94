import Direct300.Schedule

namespace Direct300.S9387

def slice : Slice := ⟨32154185642, 32157458193, 109288927406, 109300571356, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204535 := by decide +kernel

def plan : Schedule 32154185642 32157458193 109288927406 109300571356 :=
  .leaf slice bounds.1

end Direct300.S9387
