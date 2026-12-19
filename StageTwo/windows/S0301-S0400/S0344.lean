import Direct300.Schedule

namespace Direct300.S0344

def slice : Slice := ⟨1379636937, 1383451043, 3997866853, 4009527116, 11660263⟩

theorem bounds : slice.Valid ∧ slice.pages = 238382 := by decide +kernel

def plan : Schedule 1379636937 1383451043 3997866853 4009527116 :=
  .leaf slice bounds.1

end Direct300.S0344
