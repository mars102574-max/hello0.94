import Direct300.Schedule

namespace Direct300.S2522

def slice : Slice := ⟨9174275166, 9177742506, 29351254754, 29362899762, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216709 := by decide +kernel

def plan : Schedule 9174275166 9177742506 29351254754 29362899762 :=
  .leaf slice bounds.1

end Direct300.S2522
