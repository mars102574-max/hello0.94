import Direct300.Schedule

namespace Direct300.S1932

def slice : Slice := ⟨7116667690, 7120177259, 22480699190, 22492344201, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219349 := by decide +kernel

def plan : Schedule 7116667690 7120177259 22480699190 22492344201 :=
  .leaf slice bounds.1

end Direct300.S1932
