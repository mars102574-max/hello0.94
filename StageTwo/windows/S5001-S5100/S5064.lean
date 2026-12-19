import Direct300.Schedule

namespace Direct300.S5064

def slice : Slice := ⟨17836641752, 17840002894, 58952134124, 58963778075, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210072 := by decide +kernel

def plan : Schedule 17836641752 17840002894 58952134124 58963778075 :=
  .leaf slice bounds.1

end Direct300.S5064
