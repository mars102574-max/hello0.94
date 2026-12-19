import Direct300.Schedule

namespace Direct300.S8715

def slice : Slice := ⟨29951572015, 29954854986, 101464193407, 101475837356, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205186 := by decide +kernel

def plan : Schedule 29951572015 29954854986 101464193407 101475837356 :=
  .leaf slice bounds.1

end Direct300.S8715
