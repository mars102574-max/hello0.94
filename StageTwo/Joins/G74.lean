import Direct300.Schedule

namespace Direct300.S7301

def slice : Slice := ⟨25292261646, 25295569715, 84999648945, 85011292895, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206755 := by decide +kernel

def plan : Schedule 25292261646 25295569715 84999648945 85011292895 :=
  .leaf slice bounds.1

end Direct300.S7301

namespace Direct300.S7302

def slice : Slice := ⟨25295569715, 25298877764, 85011292895, 85022936843, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206754 := by decide +kernel

def plan : Schedule 25295569715 25298877764 85011292895 85022936843 :=
  .leaf slice bounds.1

end Direct300.S7302

namespace Direct300.S7303

def slice : Slice := ⟨25298877764, 25302185794, 85022936843, 85034580794, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206752 := by decide +kernel

def plan : Schedule 25298877764 25302185794 85022936843 85034580794 :=
  .leaf slice bounds.1

end Direct300.S7303

namespace Direct300.S7304

def slice : Slice := ⟨25302185794, 25305493804, 85034580794, 85046224743, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206751 := by decide +kernel

def plan : Schedule 25302185794 25305493804 85034580794 85046224743 :=
  .leaf slice bounds.1

end Direct300.S7304

namespace Direct300.S7305

def slice : Slice := ⟨25305493804, 25308801794, 85046224743, 85057868691, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206750 := by decide +kernel

def plan : Schedule 25305493804 25308801794 85046224743 85057868691 :=
  .leaf slice bounds.1

end Direct300.S7305

namespace Direct300.S7306

def slice : Slice := ⟨25308801794, 25312109765, 85057868691, 85069512640, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206749 := by decide +kernel

def plan : Schedule 25308801794 25312109765 85057868691 85069512640 :=
  .leaf slice bounds.1

end Direct300.S7306

namespace Direct300.S7307

def slice : Slice := ⟨25312109765, 25315417717, 85069512640, 85081156592, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206747 := by decide +kernel

def plan : Schedule 25312109765 25315417717 85069512640 85081156592 :=
  .leaf slice bounds.1

end Direct300.S7307

namespace Direct300.S7308

def slice : Slice := ⟨25315417717, 25318725649, 85081156592, 85092800542, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206746 := by decide +kernel

def plan : Schedule 25315417717 25318725649 85081156592 85092800542 :=
  .leaf slice bounds.1

end Direct300.S7308

namespace Direct300.S7309

def slice : Slice := ⟨25318725649, 25322033561, 85092800542, 85104444490, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206745 := by decide +kernel

def plan : Schedule 25318725649 25322033561 85092800542 85104444490 :=
  .leaf slice bounds.1

end Direct300.S7309

namespace Direct300.S7310

def slice : Slice := ⟨25322033561, 25325341454, 85104444490, 85116088440, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206744 := by decide +kernel

def plan : Schedule 25322033561 25325341454 85104444490 85116088440 :=
  .leaf slice bounds.1

end Direct300.S7310

namespace Direct300.S7311

def slice : Slice := ⟨25325341454, 25328649327, 85116088440, 85127732389, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206743 := by decide +kernel

def plan : Schedule 25325341454 25328649327 85116088440 85127732389 :=
  .leaf slice bounds.1

end Direct300.S7311

namespace Direct300.S7312

def slice : Slice := ⟨25328649327, 25331957181, 85127732389, 85139376339, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206741 := by decide +kernel

def plan : Schedule 25328649327 25331957181 85127732389 85139376339 :=
  .leaf slice bounds.1

end Direct300.S7312

namespace Direct300.S7313

def slice : Slice := ⟨25331957181, 25335265015, 85139376339, 85151020288, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206740 := by decide +kernel

def plan : Schedule 25331957181 25335265015 85139376339 85151020288 :=
  .leaf slice bounds.1

end Direct300.S7313

namespace Direct300.S7314

def slice : Slice := ⟨25335265015, 25338572830, 85151020288, 85162664238, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206739 := by decide +kernel

def plan : Schedule 25335265015 25338572830 85151020288 85162664238 :=
  .leaf slice bounds.1

end Direct300.S7314

namespace Direct300.S7315

def slice : Slice := ⟨25338572830, 25341880625, 85162664238, 85174308187, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206738 := by decide +kernel

def plan : Schedule 25338572830 25341880625 85162664238 85174308187 :=
  .leaf slice bounds.1

end Direct300.S7315

namespace Direct300.S7316

def slice : Slice := ⟨25341880625, 25345188401, 85174308187, 85185952138, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206736 := by decide +kernel

def plan : Schedule 25341880625 25345188401 85174308187 85185952138 :=
  .leaf slice bounds.1

end Direct300.S7316

namespace Direct300.S7317

def slice : Slice := ⟨25345188401, 25348496157, 85185952138, 85197596087, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206735 := by decide +kernel

def plan : Schedule 25345188401 25348496157 85185952138 85197596087 :=
  .leaf slice bounds.1

end Direct300.S7317

namespace Direct300.S7318

def slice : Slice := ⟨25348496157, 25351803893, 85197596087, 85209240034, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206734 := by decide +kernel

def plan : Schedule 25348496157 25351803893 85197596087 85209240034 :=
  .leaf slice bounds.1

end Direct300.S7318

namespace Direct300.S7319

def slice : Slice := ⟨25351803893, 25355111610, 85209240034, 85220883983, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206733 := by decide +kernel

def plan : Schedule 25351803893 25355111610 85209240034 85220883983 :=
  .leaf slice bounds.1

end Direct300.S7319

namespace Direct300.S7320

def slice : Slice := ⟨25355111610, 25358419308, 85220883983, 85232527934, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206732 := by decide +kernel

def plan : Schedule 25355111610 25358419308 85220883983 85232527934 :=
  .leaf slice bounds.1

end Direct300.S7320

namespace Direct300.S7321

def slice : Slice := ⟨25358419308, 25361726986, 85232527934, 85244171882, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206730 := by decide +kernel

def plan : Schedule 25358419308 25361726986 85232527934 85244171882 :=
  .leaf slice bounds.1

end Direct300.S7321

namespace Direct300.S7322

def slice : Slice := ⟨25361726986, 25365034645, 85244171882, 85255815834, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206729 := by decide +kernel

def plan : Schedule 25361726986 25365034645 85244171882 85255815834 :=
  .leaf slice bounds.1

end Direct300.S7322

namespace Direct300.S7323

def slice : Slice := ⟨25365034645, 25368342284, 85255815834, 85267459782, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206728 := by decide +kernel

def plan : Schedule 25365034645 25368342284 85255815834 85267459782 :=
  .leaf slice bounds.1

end Direct300.S7323

namespace Direct300.S7324

def slice : Slice := ⟨25368342284, 25371649903, 85267459782, 85279103731, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206727 := by decide +kernel

def plan : Schedule 25368342284 25371649903 85267459782 85279103731 :=
  .leaf slice bounds.1

end Direct300.S7324

namespace Direct300.S7325

def slice : Slice := ⟨25371649903, 25374957503, 85279103731, 85290747680, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206725 := by decide +kernel

def plan : Schedule 25371649903 25374957503 85279103731 85290747680 :=
  .leaf slice bounds.1

end Direct300.S7325

namespace Direct300.S7326

def slice : Slice := ⟨25374957503, 25378265084, 85290747680, 85302391631, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206724 := by decide +kernel

def plan : Schedule 25374957503 25378265084 85290747680 85302391631 :=
  .leaf slice bounds.1

end Direct300.S7326

namespace Direct300.S7327

def slice : Slice := ⟨25378265084, 25381572645, 85302391631, 85314035580, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206723 := by decide +kernel

def plan : Schedule 25378265084 25381572645 85302391631 85314035580 :=
  .leaf slice bounds.1

end Direct300.S7327

namespace Direct300.S7328

def slice : Slice := ⟨25381572645, 25384880187, 85314035580, 85325679530, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206722 := by decide +kernel

def plan : Schedule 25381572645 25384880187 85314035580 85325679530 :=
  .leaf slice bounds.1

end Direct300.S7328

namespace Direct300.S7329

def slice : Slice := ⟨25384880187, 25388187709, 85325679530, 85337323479, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206721 := by decide +kernel

def plan : Schedule 25384880187 25388187709 85325679530 85337323479 :=
  .leaf slice bounds.1

end Direct300.S7329

namespace Direct300.S7330

def slice : Slice := ⟨25388187709, 25391495211, 85337323479, 85348967426, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206719 := by decide +kernel

def plan : Schedule 25388187709 25391495211 85337323479 85348967426 :=
  .leaf slice bounds.1

end Direct300.S7330

namespace Direct300.S7331

def slice : Slice := ⟨25391495211, 25394802695, 85348967426, 85360611379, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206718 := by decide +kernel

def plan : Schedule 25391495211 25394802695 85348967426 85360611379 :=
  .leaf slice bounds.1

end Direct300.S7331

namespace Direct300.S7332

def slice : Slice := ⟨25394802695, 25398110158, 85360611379, 85372255326, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206717 := by decide +kernel

def plan : Schedule 25394802695 25398110158 85360611379 85372255326 :=
  .leaf slice bounds.1

end Direct300.S7332

namespace Direct300.S7333

def slice : Slice := ⟨25398110158, 25401417603, 85372255326, 85383899278, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206716 := by decide +kernel

def plan : Schedule 25398110158 25401417603 85372255326 85383899278 :=
  .leaf slice bounds.1

end Direct300.S7333

namespace Direct300.S7334

def slice : Slice := ⟨25401417603, 25404725027, 85383899278, 85395543225, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206714 := by decide +kernel

def plan : Schedule 25401417603 25404725027 85383899278 85395543225 :=
  .leaf slice bounds.1

end Direct300.S7334

namespace Direct300.S7335

def slice : Slice := ⟨25404725027, 25408032433, 85395543225, 85407187176, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206713 := by decide +kernel

def plan : Schedule 25404725027 25408032433 85395543225 85407187176 :=
  .leaf slice bounds.1

end Direct300.S7335

namespace Direct300.S7336

def slice : Slice := ⟨25408032433, 25411339818, 85407187176, 85418831123, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206712 := by decide +kernel

def plan : Schedule 25408032433 25411339818 85407187176 85418831123 :=
  .leaf slice bounds.1

end Direct300.S7336

namespace Direct300.S7337

def slice : Slice := ⟨25411339818, 25414647185, 85418831123, 85430475074, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206711 := by decide +kernel

def plan : Schedule 25411339818 25414647185 85418831123 85430475074 :=
  .leaf slice bounds.1

end Direct300.S7337

namespace Direct300.S7338

def slice : Slice := ⟨25414647185, 25417954532, 85430475074, 85442119024, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206710 := by decide +kernel

def plan : Schedule 25414647185 25417954532 85430475074 85442119024 :=
  .leaf slice bounds.1

end Direct300.S7338

namespace Direct300.S7339

def slice : Slice := ⟨25417954532, 25421261859, 85442119024, 85453762972, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206708 := by decide +kernel

def plan : Schedule 25417954532 25421261859 85442119024 85453762972 :=
  .leaf slice bounds.1

end Direct300.S7339

namespace Direct300.S7340

def slice : Slice := ⟨25421261859, 25424569167, 85453762972, 85465406922, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206707 := by decide +kernel

def plan : Schedule 25421261859 25424569167 85453762972 85465406922 :=
  .leaf slice bounds.1

end Direct300.S7340

namespace Direct300.S7341

def slice : Slice := ⟨25424569167, 25427876456, 85465406922, 85477050872, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206706 := by decide +kernel

def plan : Schedule 25424569167 25427876456 85465406922 85477050872 :=
  .leaf slice bounds.1

end Direct300.S7341

namespace Direct300.S7342

def slice : Slice := ⟨25427876456, 25431183725, 85477050872, 85488694822, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206705 := by decide +kernel

def plan : Schedule 25427876456 25431183725 85477050872 85488694822 :=
  .leaf slice bounds.1

end Direct300.S7342

namespace Direct300.S7343

def slice : Slice := ⟨25431183725, 25434490975, 85488694822, 85500338772, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206704 := by decide +kernel

def plan : Schedule 25431183725 25434490975 85488694822 85500338772 :=
  .leaf slice bounds.1

end Direct300.S7343

namespace Direct300.S7344

def slice : Slice := ⟨25434490975, 25437798205, 85500338772, 85511982721, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206702 := by decide +kernel

def plan : Schedule 25434490975 25437798205 85500338772 85511982721 :=
  .leaf slice bounds.1

end Direct300.S7344

namespace Direct300.S7345

def slice : Slice := ⟨25437798205, 25441105416, 85511982721, 85523626670, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206701 := by decide +kernel

def plan : Schedule 25437798205 25441105416 85511982721 85523626670 :=
  .leaf slice bounds.1

end Direct300.S7345

namespace Direct300.S7346

def slice : Slice := ⟨25441105416, 25444412607, 85523626670, 85535270618, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206700 := by decide +kernel

def plan : Schedule 25441105416 25444412607 85523626670 85535270618 :=
  .leaf slice bounds.1

end Direct300.S7346

namespace Direct300.S7347

def slice : Slice := ⟨25444412607, 25447719779, 85535270618, 85546914568, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206699 := by decide +kernel

def plan : Schedule 25444412607 25447719779 85535270618 85546914568 :=
  .leaf slice bounds.1

end Direct300.S7347

namespace Direct300.S7348

def slice : Slice := ⟨25447719779, 25451026931, 85546914568, 85558558516, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206697 := by decide +kernel

def plan : Schedule 25447719779 25451026931 85546914568 85558558516 :=
  .leaf slice bounds.1

end Direct300.S7348

namespace Direct300.S7349

def slice : Slice := ⟨25451026931, 25454334064, 85558558516, 85570202465, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206696 := by decide +kernel

def plan : Schedule 25451026931 25454334064 85558558516 85570202465 :=
  .leaf slice bounds.1

end Direct300.S7349

namespace Direct300.S7350

def slice : Slice := ⟨25454334064, 25457641178, 85570202465, 85581846416, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206695 := by decide +kernel

def plan : Schedule 25454334064 25457641178 85570202465 85581846416 :=
  .leaf slice bounds.1

end Direct300.S7350

namespace Direct300.S7351

def slice : Slice := ⟨25457641178, 25460948272, 85581846416, 85593490364, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206694 := by decide +kernel

def plan : Schedule 25457641178 25460948272 85581846416 85593490364 :=
  .leaf slice bounds.1

end Direct300.S7351

namespace Direct300.S7352

def slice : Slice := ⟨25460948272, 25464255347, 85593490364, 85605134315, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206693 := by decide +kernel

def plan : Schedule 25460948272 25464255347 85593490364 85605134315 :=
  .leaf slice bounds.1

end Direct300.S7352

namespace Direct300.S7353

def slice : Slice := ⟨25464255347, 25467562403, 85605134315, 85616778265, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206691 := by decide +kernel

def plan : Schedule 25464255347 25467562403 85605134315 85616778265 :=
  .leaf slice bounds.1

end Direct300.S7353

namespace Direct300.S7354

def slice : Slice := ⟨25467562403, 25470869439, 85616778265, 85628422215, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206690 := by decide +kernel

def plan : Schedule 25467562403 25470869439 85616778265 85628422215 :=
  .leaf slice bounds.1

end Direct300.S7354

namespace Direct300.S7355

def slice : Slice := ⟨25470869439, 25474176455, 85628422215, 85640066163, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206689 := by decide +kernel

def plan : Schedule 25470869439 25474176455 85628422215 85640066163 :=
  .leaf slice bounds.1

end Direct300.S7355

namespace Direct300.S7356

def slice : Slice := ⟨25474176455, 25477483452, 85640066163, 85651710111, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206688 := by decide +kernel

def plan : Schedule 25474176455 25477483452 85640066163 85651710111 :=
  .leaf slice bounds.1

end Direct300.S7356

namespace Direct300.S7357

def slice : Slice := ⟨25477483452, 25480790430, 85651710111, 85663354061, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206687 := by decide +kernel

def plan : Schedule 25477483452 25480790430 85651710111 85663354061 :=
  .leaf slice bounds.1

end Direct300.S7357

namespace Direct300.S7358

def slice : Slice := ⟨25480790430, 25484097388, 85663354061, 85674998010, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206685 := by decide +kernel

def plan : Schedule 25480790430 25484097388 85663354061 85674998010 :=
  .leaf slice bounds.1

end Direct300.S7358

namespace Direct300.S7359

def slice : Slice := ⟨25484097388, 25487404327, 85674998010, 85686641959, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206684 := by decide +kernel

def plan : Schedule 25484097388 25487404327 85674998010 85686641959 :=
  .leaf slice bounds.1

end Direct300.S7359

namespace Direct300.S7360

def slice : Slice := ⟨25487404327, 25490711247, 85686641959, 85698285910, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206683 := by decide +kernel

def plan : Schedule 25487404327 25490711247 85686641959 85698285910 :=
  .leaf slice bounds.1

end Direct300.S7360

namespace Direct300.S7361

def slice : Slice := ⟨25490711247, 25494018147, 85698285910, 85709929858, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206682 := by decide +kernel

def plan : Schedule 25490711247 25494018147 85698285910 85709929858 :=
  .leaf slice bounds.1

end Direct300.S7361

namespace Direct300.S7362

def slice : Slice := ⟨25494018147, 25497325028, 85709929858, 85721573809, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206681 := by decide +kernel

def plan : Schedule 25494018147 25497325028 85709929858 85721573809 :=
  .leaf slice bounds.1

end Direct300.S7362

namespace Direct300.S7363

def slice : Slice := ⟨25497325028, 25500631889, 85721573809, 85733217757, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206679 := by decide +kernel

def plan : Schedule 25497325028 25500631889 85721573809 85733217757 :=
  .leaf slice bounds.1

end Direct300.S7363

namespace Direct300.S7364

def slice : Slice := ⟨25500631889, 25503938731, 85733217757, 85744861706, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206678 := by decide +kernel

def plan : Schedule 25500631889 25503938731 85733217757 85744861706 :=
  .leaf slice bounds.1

end Direct300.S7364

namespace Direct300.S7365

def slice : Slice := ⟨25503938731, 25507245554, 85744861706, 85756505656, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206677 := by decide +kernel

def plan : Schedule 25503938731 25507245554 85744861706 85756505656 :=
  .leaf slice bounds.1

end Direct300.S7365

namespace Direct300.S7366

def slice : Slice := ⟨25507245554, 25510552357, 85756505656, 85768149605, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206676 := by decide +kernel

def plan : Schedule 25507245554 25510552357 85756505656 85768149605 :=
  .leaf slice bounds.1

end Direct300.S7366

namespace Direct300.S7367

def slice : Slice := ⟨25510552357, 25513859141, 85768149605, 85779793555, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206674 := by decide +kernel

def plan : Schedule 25510552357 25513859141 85768149605 85779793555 :=
  .leaf slice bounds.1

end Direct300.S7367

namespace Direct300.S7368

def slice : Slice := ⟨25513859141, 25517165906, 85779793555, 85791437506, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206673 := by decide +kernel

def plan : Schedule 25513859141 25517165906 85779793555 85791437506 :=
  .leaf slice bounds.1

end Direct300.S7368

namespace Direct300.S7369

def slice : Slice := ⟨25517165906, 25520472651, 85791437506, 85803081455, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206672 := by decide +kernel

def plan : Schedule 25517165906 25520472651 85791437506 85803081455 :=
  .leaf slice bounds.1

end Direct300.S7369

namespace Direct300.S7370

def slice : Slice := ⟨25520472651, 25523779377, 85803081455, 85814725404, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206671 := by decide +kernel

def plan : Schedule 25520472651 25523779377 85803081455 85814725404 :=
  .leaf slice bounds.1

end Direct300.S7370

namespace Direct300.S7371

def slice : Slice := ⟨25523779377, 25527086083, 85814725404, 85826369352, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206670 := by decide +kernel

def plan : Schedule 25523779377 25527086083 85814725404 85826369352 :=
  .leaf slice bounds.1

end Direct300.S7371

namespace Direct300.S7372

def slice : Slice := ⟨25527086083, 25530392770, 85826369352, 85838013302, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206668 := by decide +kernel

def plan : Schedule 25527086083 25530392770 85826369352 85838013302 :=
  .leaf slice bounds.1

end Direct300.S7372

namespace Direct300.S7373

def slice : Slice := ⟨25530392770, 25533699438, 85838013302, 85849657253, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206667 := by decide +kernel

def plan : Schedule 25530392770 25533699438 85838013302 85849657253 :=
  .leaf slice bounds.1

end Direct300.S7373

namespace Direct300.S7374

def slice : Slice := ⟨25533699438, 25537006086, 85849657253, 85861301201, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206666 := by decide +kernel

def plan : Schedule 25533699438 25537006086 85849657253 85861301201 :=
  .leaf slice bounds.1

end Direct300.S7374

namespace Direct300.S7375

def slice : Slice := ⟨25537006086, 25540312715, 85861301201, 85872945150, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206665 := by decide +kernel

def plan : Schedule 25537006086 25540312715 85861301201 85872945150 :=
  .leaf slice bounds.1

end Direct300.S7375

namespace Direct300.S7376

def slice : Slice := ⟨25540312715, 25543619325, 85872945150, 85884589101, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206664 := by decide +kernel

def plan : Schedule 25540312715 25543619325 85872945150 85884589101 :=
  .leaf slice bounds.1

end Direct300.S7376

namespace Direct300.S7377

def slice : Slice := ⟨25543619325, 25546925915, 85884589101, 85896233049, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206662 := by decide +kernel

def plan : Schedule 25543619325 25546925915 85884589101 85896233049 :=
  .leaf slice bounds.1

end Direct300.S7377

namespace Direct300.S7378

def slice : Slice := ⟨25546925915, 25550232486, 85896233049, 85907876998, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206661 := by decide +kernel

def plan : Schedule 25546925915 25550232486 85896233049 85907876998 :=
  .leaf slice bounds.1

end Direct300.S7378

namespace Direct300.S7379

def slice : Slice := ⟨25550232486, 25553539038, 85907876998, 85919520949, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206660 := by decide +kernel

def plan : Schedule 25550232486 25553539038 85907876998 85919520949 :=
  .leaf slice bounds.1

end Direct300.S7379

namespace Direct300.S7380

def slice : Slice := ⟨25553539038, 25556845570, 85919520949, 85931164896, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206659 := by decide +kernel

def plan : Schedule 25553539038 25556845570 85919520949 85931164896 :=
  .leaf slice bounds.1

end Direct300.S7380

namespace Direct300.S7381

def slice : Slice := ⟨25556845570, 25560152083, 85931164896, 85942808846, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206658 := by decide +kernel

def plan : Schedule 25556845570 25560152083 85931164896 85942808846 :=
  .leaf slice bounds.1

end Direct300.S7381

namespace Direct300.S7382

def slice : Slice := ⟨25560152083, 25563458577, 85942808846, 85954452797, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206656 := by decide +kernel

def plan : Schedule 25560152083 25563458577 85942808846 85954452797 :=
  .leaf slice bounds.1

end Direct300.S7382

namespace Direct300.S7383

def slice : Slice := ⟨25563458577, 25566765051, 85954452797, 85966096746, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206655 := by decide +kernel

def plan : Schedule 25563458577 25566765051 85954452797 85966096746 :=
  .leaf slice bounds.1

end Direct300.S7383

namespace Direct300.S7384

def slice : Slice := ⟨25566765051, 25570071506, 85966096746, 85977740695, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206654 := by decide +kernel

def plan : Schedule 25566765051 25570071506 85966096746 85977740695 :=
  .leaf slice bounds.1

end Direct300.S7384

namespace Direct300.S7385

def slice : Slice := ⟨25570071506, 25573377942, 85977740695, 85989384645, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206653 := by decide +kernel

def plan : Schedule 25570071506 25573377942 85977740695 85989384645 :=
  .leaf slice bounds.1

end Direct300.S7385

namespace Direct300.S7386

def slice : Slice := ⟨25573377942, 25576684358, 85989384645, 86001028594, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206651 := by decide +kernel

def plan : Schedule 25573377942 25576684358 85989384645 86001028594 :=
  .leaf slice bounds.1

end Direct300.S7386

namespace Direct300.S7387

def slice : Slice := ⟨25576684358, 25579990755, 86001028594, 86012672543, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206650 := by decide +kernel

def plan : Schedule 25576684358 25579990755 86001028594 86012672543 :=
  .leaf slice bounds.1

end Direct300.S7387

namespace Direct300.S7388

def slice : Slice := ⟨25579990755, 25583297133, 86012672543, 86024316494, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206649 := by decide +kernel

def plan : Schedule 25579990755 25583297133 86012672543 86024316494 :=
  .leaf slice bounds.1

end Direct300.S7388

namespace Direct300.S7389

def slice : Slice := ⟨25583297133, 25586603491, 86024316494, 86035960442, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206648 := by decide +kernel

def plan : Schedule 25583297133 25586603491 86024316494 86035960442 :=
  .leaf slice bounds.1

end Direct300.S7389

namespace Direct300.S7390

def slice : Slice := ⟨25586603491, 25589909830, 86035960442, 86047604391, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206647 := by decide +kernel

def plan : Schedule 25586603491 25589909830 86035960442 86047604391 :=
  .leaf slice bounds.1

end Direct300.S7390

namespace Direct300.S7391

def slice : Slice := ⟨25589909830, 25593216150, 86047604391, 86059248342, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206645 := by decide +kernel

def plan : Schedule 25589909830 25593216150 86047604391 86059248342 :=
  .leaf slice bounds.1

end Direct300.S7391

namespace Direct300.S7392

def slice : Slice := ⟨25593216150, 25596522451, 86059248342, 86070892292, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206644 := by decide +kernel

def plan : Schedule 25593216150 25596522451 86059248342 86070892292 :=
  .leaf slice bounds.1

end Direct300.S7392

namespace Direct300.S7393

def slice : Slice := ⟨25596522451, 25599828732, 86070892292, 86082536240, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206643 := by decide +kernel

def plan : Schedule 25596522451 25599828732 86070892292 86082536240 :=
  .leaf slice bounds.1

end Direct300.S7393

namespace Direct300.S7394

def slice : Slice := ⟨25599828732, 25603134994, 86082536240, 86094180191, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206642 := by decide +kernel

def plan : Schedule 25599828732 25603134994 86082536240 86094180191 :=
  .leaf slice bounds.1

end Direct300.S7394

namespace Direct300.S7395

def slice : Slice := ⟨25603134994, 25606441236, 86094180191, 86105824138, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206641 := by decide +kernel

def plan : Schedule 25603134994 25606441236 86094180191 86105824138 :=
  .leaf slice bounds.1

end Direct300.S7395

namespace Direct300.S7396

def slice : Slice := ⟨25606441236, 25609747460, 86105824138, 86117468090, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206639 := by decide +kernel

def plan : Schedule 25606441236 25609747460 86105824138 86117468090 :=
  .leaf slice bounds.1

end Direct300.S7396

namespace Direct300.S7397

def slice : Slice := ⟨25609747460, 25613053664, 86117468090, 86129112040, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206638 := by decide +kernel

def plan : Schedule 25609747460 25613053664 86117468090 86129112040 :=
  .leaf slice bounds.1

end Direct300.S7397

namespace Direct300.S7398

def slice : Slice := ⟨25613053664, 25616359848, 86129112040, 86140755986, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206637 := by decide +kernel

def plan : Schedule 25613053664 25616359848 86129112040 86140755986 :=
  .leaf slice bounds.1

end Direct300.S7398

namespace Direct300.S7399

def slice : Slice := ⟨25616359848, 25619666014, 86140755986, 86152399938, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206636 := by decide +kernel

def plan : Schedule 25616359848 25619666014 86140755986 86152399938 :=
  .leaf slice bounds.1

end Direct300.S7399

namespace Direct300.S7400

def slice : Slice := ⟨25619666014, 25622972160, 86152399938, 86164043886, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206635 := by decide +kernel

def plan : Schedule 25619666014 25622972160 86152399938 86164043886 :=
  .leaf slice bounds.1

end Direct300.S7400

namespace Direct300.G74

def b19 : Schedule 25292261646 25622972160 84999648945 86164043886 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7301.plan
              (.join S7302.plan S7303.plan))
            (.join
              S7304.plan
              (.join S7305.plan S7306.plan)))
          (.join
            (.join
              S7307.plan
              (.join S7308.plan S7309.plan))
            (.join
              S7310.plan
              (.join S7311.plan S7312.plan))))
        (.join
          (.join
            (.join
              S7313.plan
              (.join S7314.plan S7315.plan))
            (.join
              S7316.plan
              (.join S7317.plan S7318.plan)))
          (.join
            (.join
              S7319.plan
              (.join S7320.plan S7321.plan))
            (.join
              (.join S7322.plan S7323.plan)
              (.join S7324.plan S7325.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7326.plan
              (.join S7327.plan S7328.plan))
            (.join
              S7329.plan
              (.join S7330.plan S7331.plan)))
          (.join
            (.join
              S7332.plan
              (.join S7333.plan S7334.plan))
            (.join
              S7335.plan
              (.join S7336.plan S7337.plan))))
        (.join
          (.join
            (.join
              S7338.plan
              (.join S7339.plan S7340.plan))
            (.join
              S7341.plan
              (.join S7342.plan S7343.plan)))
          (.join
            (.join
              S7344.plan
              (.join S7345.plan S7346.plan))
            (.join
              (.join S7347.plan S7348.plan)
              (.join S7349.plan S7350.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7351.plan
              (.join S7352.plan S7353.plan))
            (.join
              S7354.plan
              (.join S7355.plan S7356.plan)))
          (.join
            (.join
              S7357.plan
              (.join S7358.plan S7359.plan))
            (.join
              S7360.plan
              (.join S7361.plan S7362.plan))))
        (.join
          (.join
            (.join
              S7363.plan
              (.join S7364.plan S7365.plan))
            (.join
              S7366.plan
              (.join S7367.plan S7368.plan)))
          (.join
            (.join
              S7369.plan
              (.join S7370.plan S7371.plan))
            (.join
              (.join S7372.plan S7373.plan)
              (.join S7374.plan S7375.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7376.plan
              (.join S7377.plan S7378.plan))
            (.join
              S7379.plan
              (.join S7380.plan S7381.plan)))
          (.join
            (.join
              S7382.plan
              (.join S7383.plan S7384.plan))
            (.join
              S7385.plan
              (.join S7386.plan S7387.plan))))
        (.join
          (.join
            (.join
              S7388.plan
              (.join S7389.plan S7390.plan))
            (.join
              S7391.plan
              (.join S7392.plan S7393.plan)))
          (.join
            (.join
              S7394.plan
              (.join S7395.plan S7396.plan))
            (.join
              (.join S7397.plan S7398.plan)
              (.join S7399.plan S7400.plan)))))))

end Direct300.G74
