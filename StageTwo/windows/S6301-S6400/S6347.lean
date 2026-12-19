import Direct300.Schedule

namespace Direct300.S6347

def slice : Slice := ⟨22127000191, 22130328379, 73891321212, 73902965162, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208012 := by decide +kernel

def plan : Schedule 22127000191 22130328379 73891321212 73902965162 :=
  .leaf slice bounds.1

end Direct300.S6347
