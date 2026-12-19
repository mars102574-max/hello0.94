import Direct300.Schedule

namespace Direct300.S1291

def slice : Slice := ⟨4847443693, 4851019094, 15016248148, 15027893157, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223463 := by decide +kernel

def plan : Schedule 4847443693 4851019094 15016248148 15027893157 :=
  .leaf slice bounds.1

end Direct300.S1291
