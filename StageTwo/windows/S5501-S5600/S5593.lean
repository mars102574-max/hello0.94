import Direct300.Schedule

namespace Direct300.S5593

def slice : Slice := ⟨19610767991, 19614114555, 65111783361, 65123427309, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209161 := by decide +kernel

def plan : Schedule 19610767991 19614114555 65111783361 65123427309 :=
  .leaf slice bounds.1

end Direct300.S5593
