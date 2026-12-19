import Direct300.Schedule

namespace Direct300.S1305

def slice : Slice := ⟨4897487628, 4901061236, 15179278280, 15190923289, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223351 := by decide +kernel

def plan : Schedule 4897487628 4901061236 15179278280 15190923289 :=
  .leaf slice bounds.1

end Direct300.S1305
