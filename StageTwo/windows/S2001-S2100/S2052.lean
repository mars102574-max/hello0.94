import Direct300.Schedule

namespace Direct300.S2052

def slice : Slice := ⟨7537236245, 7540736177, 23878100322, 23889745331, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218746 := by decide +kernel

def plan : Schedule 7537236245 7540736177 23878100322 23889745331 :=
  .leaf slice bounds.1

end Direct300.S2052
