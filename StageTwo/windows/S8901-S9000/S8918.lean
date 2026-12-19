import Direct300.Schedule

namespace Direct300.S8918

def slice : Slice := ⟨30617686820, 30620966554, 103827915134, 103839559084, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204984 := by decide +kernel

def plan : Schedule 30617686820 30620966554 103827915134 103839559084 :=
  .leaf slice bounds.1

end Direct300.S8918
