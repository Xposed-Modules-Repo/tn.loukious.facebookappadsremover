# Facebook App Ads Remover

An Xposed module that removes ads and unwanted content from the Facebook Android app, with media downloads, playback controls and account tools.

Current version: **1.29** (`versionCode 30`).

## Requirements

- Android **8.1 or newer**.
- A compatible Xposed framework supporting the modern libxposed API **101 or newer** (rooted LSPosed / Vector, or rootless JingMatrix LSPatch in Manager or Embedded mode). Development testing uses Vector with API 102.
- The main Facebook app, **`com.facebook.katana`** (or a renamed/cloned Facebook package). Facebook Lite and the separate Messenger app are not supported.

Development and device testing have covered Facebook **576.0.0.42.73**, **580.0.0.51.74**, **587.0.0.39.55**, **588.x / 589.x** and **591.1.0.61.56**. Facebook 571 and earlier are unsupported. Facebook updates can change individual features; compatibility with arbitrary versions is not guaranteed.

## Install

1. Download and install the APK from [Releases](https://github.com/Xposed-Modules-Repo/tn.loukious.facebookappadsremover/releases).
2. Enable the module in your Xposed manager and select **Facebook** (or your Facebook clone) as its scope — or patch Facebook with JingMatrix LSPatch (Manager or Embedded mode).
3. Fully close Facebook and reopen it so the module loads.
4. Open **Facebook App Ads Remover** from its launcher icon, your Xposed manager, or by **long-pressing the Facebook logo** at the top of your News Feed (which also opens built-in settings in LSPatch Embedded mode).

Feature switches stay disabled until the settings app connects to the framework. The first Facebook launch after a module or Facebook update can take longer while features are discovered.

## Features

- **Ads:** block sponsored News Feed posts, Story and Reels ads, Marketplace promotions and Instant Games ads. Extra feed protection also covers supported cached-feed paths. Supported rewarded games can still grant rewards after an ad is skipped.
- **Feed filters:** hide Threads posts, Reels, suggestions, People You May Know, Stories blocks and detected Facebook-labeled AI content. Filter posts by keywords (including shared posts and Facebook's automatic photo OCR/alt-text descriptions), block automatic & Back-button feed refreshes, and optionally have Back on the News Feed leave Facebook immediately without scrolling up.
- **Stories:** watch without marking stories as seen, or hide the Stories tray.
- **Appearance:** force dark mode, use true-black AMOLED backgrounds, and optionally use your wallpaper's Material You colors on Android 12 or newer: for buttons, links, switches and the selected tab, and as a tint for dark pages, cards and grey buttons. AMOLED mode requires Facebook's dark theme or Force dark mode. **Turn off HDR** requests normal-brightness photo and video output where Android supports it; actual HDR suppression still needs verification on an HDR-capable phone.
- **Privacy:** allow screenshots and recording, block Facebook's capture detection, hide your active status, and block Facebook's data collection.
- **Navigation:** hide Reels, Marketplace or Gaming tabs while keeping their destinations accessible elsewhere.
- **Menu:** hide Facebook side-menu entries individually or by section, hide Your shortcuts, and optionally show all entries without the See more button. Includes controls for Settings & privacy, Help & support and Other Meta products, with support for both list and tile-grid menus.
- **Links:** use an external browser optionally remove Facebook redirect tracking, and clean links you copy, including `facebook.com/share/…` links. Facebook pages and login flows stay in the app.
- **Media:** download the active Reel or Story, choose media quality, use a browser or the built-in downloader, and optionally trigger downloads from copied Facebook links. Optionally enable **Show repost buttons** (off by default) to repost active Reels and Stories to a Facebook Page you manage.
- **Video:** resume playback position, keep the current video playing in the background, and set a default **Video speed** (`1.25×`–`3×`) for every new video while preserving manual speed changes.
- **Chats inside Facebook:** open chats in Facebook even when the Messenger app is installed. For those chats, optionally hide typing, "seen" in encrypted chats and Instants views, send original photos and videos, record better voice messages, save voice messages, and reopen view-once photos and videos while Facebook still has them.
- **Uploads:** upload original photos and videos without shrinking or converting them.
- **Internal menu:** open the settings that Facebook's own developers use.
- **Patched Facebook (without root):** show a re-signed Facebook its original signature, and prepare an APK that installs beside Messenger and Instagram.
- **Account:** export and restore Facebook login-session files (including Android 8.1 / 9).
- **Module:** show or hide the launcher icon without disabling the module.

Ad blocking, external browsing, browser downloads, contextual download buttons and the signature bypass default **ON**. Other optional switches default **OFF**.

Ad-family settings are independent, but methods shared by Stories and Reels may require both ad switches to be enabled. Feed-filter coverage depends on the hooks available in your Facebook version; hiding many suggestions can slow feed loading.

## Settings and restarting Facebook

The settings app has a home/status screen (including Facebook version detection and a supported versions list), separate feature pages, Diagnostics and About. It follows your system light/dark theme and uses wallpaper colors on Android 12 or newer.

When settings have changed since Facebook started, Facebook prompts to restart the next time you open it; **Later** hides the prompt until you change something else, and undoing a change needs no restart.

You can also open settings directly from inside Facebook by **long-pressing the Facebook logo** at the top of the News Feed (opening the standalone settings app on rooted / LSPatch Manager setups, or a built-in settings dialog in LSPatch Embedded mode).

## Account backups

**Export** saves Facebook's live authentication/login-session files to `Download/FacebookAppAdsRemover` as `FBAR-Session-*.json`. Separately captured tokens and cookies are not added to the export.

**Import latest** restores the newest backup. **Import from file** lets you select a backup, including one copied from another device. After a successful import, Facebook closes so you can reopen it with the restored login.

Backups contain login credentials and can give access to your account. Keep them private and do not attach them to issue reports.

## Diagnostics

Open Facebook before using **Save report** or **Share report**. Reports contain sanitized configuration and hook-discovery diagnostics, excluding raw activity and media payloads. Pending requests and private cached reports survive settings recreation, including while the system save picker is open.

When reporting a problem, include your Facebook version, framework version, the affected feature and a diagnostics report.

## Hide the launcher icon

The **Module** page can hide the launcher icon. You can still reopen settings by **long-pressing the Facebook logo** or from the Xposed manager's module list. Hiding the icon does not disable Facebook's hooks.

On Pixel Launcher, searching for the module can still show an App Info entry even when its drawer icon is hidden.

## Support and source

- [Report a problem or request a feature](https://github.com/Loukious/FacebookAppAdsRemover/issues)
- [Source code and technical documentation](https://github.com/Loukious/FacebookAppAdsRemover)
- [Support development](https://buymeacoffee.com/loukious)

This repository hosts the module listing and release APKs. Development source is maintained in the linked source repository.
