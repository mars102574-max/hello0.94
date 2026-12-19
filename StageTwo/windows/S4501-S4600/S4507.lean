import Direct300.Schedule

namespace Direct300.S4507

def slice : Slice := ⟨15959772990, 15963151386, 52466454307, 52478098254, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211150 := by decide +kernel

def plan : Schedule 15959772990 15963151386 52466454307 52478098254 :=
  .leaf slice bounds.1

end Direct300.S4507
