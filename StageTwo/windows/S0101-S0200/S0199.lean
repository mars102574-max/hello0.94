import Direct300.Schedule

namespace Direct300.S0199

def slice : Slice := ⟨819616050, 823536226, 2307128242, 2318788507, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 245011 := by decide +kernel

def plan : Schedule 819616050 823536226 2307128242 2318788507 :=
  .leaf slice bounds.1

end Direct300.S0199
