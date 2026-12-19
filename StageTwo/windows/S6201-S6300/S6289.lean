import Direct300.Schedule

namespace Direct300.S6289

def slice : Slice := ⟨21933926223, 21937255738, 73215972145, 73227616096, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208095 := by decide +kernel

def plan : Schedule 21933926223 21937255738 73215972145 73227616096 :=
  .leaf slice bounds.1

end Direct300.S6289
