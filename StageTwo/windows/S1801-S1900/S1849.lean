import Direct300.Schedule

namespace Direct300.S1849

def slice : Slice := ⟨6825079512, 6828596136, 21514163407, 21525808418, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219789 := by decide +kernel

def plan : Schedule 6825079512 6828596136 21514163407 21525808418 :=
  .leaf slice bounds.1

end Direct300.S1849
