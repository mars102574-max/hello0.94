import Direct300.Schedule

namespace Direct300.S8082

def slice : Slice := ⟨27870122951, 27873416566, 94093573434, 94105217381, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205851 := by decide +kernel

def plan : Schedule 27870122951 27873416566 94093573434 94105217381 :=
  .leaf slice bounds.1

end Direct300.S8082
